// Copyright (c) 2025-2026 Wangjie & XiangShan Integration
// Licensed under Mulan PSL v2.

package xiangshan.frontend.bpu.semantage

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.XSPerfAccumulate
import utility.sram.SRAMTemplate
import xiangshan.frontend.Pc
import xiangshan.frontend.bpu.BpuModule
import xiangshan.frontend.bpu.BpuRedirect
import xiangshan.frontend.bpu.BpuTrain
import xiangshan.frontend.bpu.HalfAlignHelper
import xiangshan.frontend.bpu.StageCtrl

/**
 * Wangjie Rev 4.0 Single-Cycle 3.500 KiB S1 Mini-TAGE Direction Predictor (s1_minitage.sv & mtp3t_rvi_pkg.sv):
 * - Bank 1 (T1): 512 entries x 28 bits (9b non-zero tag + 6 x 3b ctr + 1b u), L = 10b GHR
 * - Bank 2 (T2): 512 entries x 28 bits (9b non-zero tag + 6 x 3b ctr + 1b u), L = 28b GHR
 * - Total Storage: 2 x 512 x 28 = 28,672 bits = 3.500 KiB (exact), S1_FWD_ON_COLL = false
 * - Unified Multi-Slot 6-Slot Macro-Block GHR Shift (mtage_ghr_shift_block) & Bit-Exact Checkpoint Rollback
 * - Parallel with uFTB/aBTB in S1; S1 hit forwarded to S2 so MainBTB preserves dynamic Mini-TAGE direction
 */
class SemantageS1MiniTage(implicit p: Parameters)
    extends BpuModule
    with HasSemantageParameters
    with HalfAlignHelper {

  class SemantageS1MiniTageIO extends Bundle {
    val enable:         Bool                       = Input(Bool())
    val stageCtrl:      StageCtrl                  = Input(new StageCtrl)
    val startPc:        Pc                         = Input(Pc())
    val s1_startPc:     Pc                         = Input(Pc())
    val s1_baseSlotMask:   UInt                    = Input(UInt(MtageSlots.W))
    val s1_baseDirMask:    UInt                    = Input(UInt(MtageSlots.W))
    val s1_macroCondShift: UInt                    = Input(UInt(2.W))
    val s2_override:    Bool                       = Input(Bool())
    val s2_slotMask:    UInt                       = Input(UInt(MtageSlots.W))
    val s2_dirMask:     UInt                       = Input(UInt(MtageSlots.W))
    val s3_override:    Bool                       = Input(Bool())
    val s3_slotMask:    UInt                       = Input(UInt(MtageSlots.W))
    val s3_dirMask:     UInt                       = Input(UInt(MtageSlots.W))
    val redirect:       Valid[BpuRedirect]         = Input(Valid(new BpuRedirect))
    val train:          BpuTrain                   = Input(new BpuTrain)

    val sramResetDone: Bool                       = Output(Bool())
    val s0_ghr:        UInt                       = Output(UInt(MtageGhrT2Len.W))
    val s1_ghr:        UInt                       = Output(UInt(MtageGhrT2Len.W))
    val s1_nextGhr:    UInt                       = Output(UInt(MtageGhrT2Len.W))
    val s1_predDir:    UInt                       = Output(UInt(MtageSlots.W))
    val s1_predConf:   UInt                       = Output(UInt(MtageSlots.W))
    val s1_predStrong: UInt                       = Output(UInt(MtageSlots.W))
    val s1_mtageHit:   Bool                       = Output(Bool())
    val s1_provider:   UInt                       = Output(UInt(2.W))
    val redirectMeta:  SemantageMtageRedirectMeta = Output(new SemantageMtageRedirectMeta)
    val resolveMeta:   SemantageMtageResolveMeta  = Output(new SemantageMtageResolveMeta)
  }

  val io: SemantageS1MiniTageIO = IO(new SemantageS1MiniTageIO)

  private val ProvBase = 0.U(2.W)
  private val ProvT1   = 1.U(2.W)
  private val ProvT2   = 2.U(2.W)

  // Map 5-bit halfword cfiPosition (0..31) monotonically to 6 macro-block slots (0..5)
  def cfiPosToSlot6(cfiPos: UInt): UInt = {
    val padded = cfiPos.pad(CfiPositionWidth)
    val q      = padded(CfiPositionWidth - 1, (CfiPositionWidth - 3).max(0))
    Mux(q >= (MtageSlots - 1).U, (MtageSlots - 1).U(3.W), q.pad(3))
  }

  // Exact folded index/tag hash functions from mtp3t_rvi_pkg.sv (non-zero 9-bit tag, 0 reserved for cold invalid)
  private def calcIdxT1(pcW: UInt, ghr: UInt): UInt =
    pcW(8, 0) ^ pcW(17, 9) ^ ghr(8, 0) ^ Cat(0.U(8.W), ghr(9))

  private def calcTagT1(pcW: UInt, ghr: UInt): UInt = {
    val raw = pcW(17, 9) ^ pcW(26, 18) ^ ghr(9, 1) ^ Cat(ghr(0), ghr(8, 1))
    Mux(raw === 0.U, 1.U(MtageTagBits.W), raw)
  }

  private def calcIdxT2(pcW: UInt, ghr: UInt): UInt = {
    val ghrFold = ghr(8, 0) ^ ghr(17, 9) ^ ghr(26, 18) ^ Cat(0.U(8.W), ghr(27))
    pcW(8, 0) ^ pcW(17, 9) ^ ghrFold
  }

  private def calcTagT2(pcW: UInt, ghr: UInt): UInt = {
    val raw = pcW(17, 9) ^ pcW(26, 18) ^ ghr(9, 1) ^ ghr(18, 10) ^ ghr(27, 19)
    Mux(raw === 0.U, 1.U(MtageTagBits.W), raw)
  }

  private def satCtr3Upd(ctr: UInt, taken: Bool): UInt =
    Mux(taken, Mux(ctr === 7.U, 7.U, ctr + 1.U), Mux(ctr === 0.U, 0.U, ctr - 1.U))

  // Unified Multi-Slot Macro-Block GHR Shift (up to & including first Taken slot, exact match to mtage_ghr_shift_block)
  private def mtageGhrShiftBlock(ghrIn: UInt, slotMask: UInt, predDir: UInt): UInt = {
    var curGhr  = ghrIn
    var stopped = false.B
    for (s <- 0 until MtageSlots) {
      val active = !stopped && slotMask(s)
      val dirBit = predDir(s)
      curGhr  = Mux(active, Cat(curGhr(MtageGhrT2Len - 2, 0), dirBit), curGhr)
      stopped = stopped || (active && dirBit)
    }
    curGhr
  }

  // 2 x 512 x 28-bit 1R1W SRAMs (Exact 28,672 bits = 3.500 KiB, S1_FWD_ON_COLL = false)
  private val sramT1 = Module(new SRAMTemplate(
    new SemantageMtageEntry(MtageTagBits, MtageSlots, MtageCtrWidth),
    set = MtageEntries,
    way = MtageWays,
    singlePort = false,
    shouldReset = true,
    holdRead = true,
    bypassWrite = MtageS1FwdOnColl,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_s1_mtage_t1")
  ))

  private val sramT2 = Module(new SRAMTemplate(
    new SemantageMtageEntry(MtageTagBits, MtageSlots, MtageCtrWidth),
    set = MtageEntries,
    way = MtageWays,
    singlePort = false,
    shouldReset = true,
    holdRead = true,
    bypassWrite = MtageS1FwdOnColl,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_s1_mtage_t2")
  ))

  io.sramResetDone := sramT1.io.resetDone && sramT2.io.resetDone

  /* --------------------------------------------------------------------------------------------------------------
     1. Unified 28-bit Speculative GHR with Zero-Bubble S1->S0 Direct Drive & Checkpoint Rollback
     -------------------------------------------------------------------------------------------------------------- */
  private val ghrReg   = RegInit(0.U(MtageGhrT2Len.W))
  private val s0_fire  = io.stageCtrl.s0_fire && io.enable
  private val s1_fire  = io.stageCtrl.s1_fire && io.enable
  private val s2_fire  = io.stageCtrl.s2_fire && io.enable

  private val s1_ghrPre      = RegEnable(io.s0_ghr, 0.U(MtageGhrT2Len.W), s0_fire)
  private val s2_ghrPre      = RegEnable(s1_ghrPre, 0.U(MtageGhrT2Len.W), s1_fire)
  private val s3_ghrPre      = RegEnable(s2_ghrPre, 0.U(MtageGhrT2Len.W), s2_fire)
  private val s2_startPcBit5 = RegEnable(io.s1_startPc(FetchBlockAlignWidth), false.B, s1_fire)
  private val s3_startPcBit5 = RegEnable(s2_startPcBit5, false.B, s2_fire)

  private val s1_effPredDir  = (io.s1_predDir & io.s1_predConf) | (io.s1_baseDirMask & (~io.s1_predConf).asUInt)
  private val s1_baseGhrRaw  = mtageGhrShiftBlock(s1_ghrPre, io.s1_baseSlotMask, io.s1_baseDirMask)
  private val s1_baseGhrPost = MuxLookup(io.s1_macroCondShift, s1_baseGhrRaw)(Seq(
    1.U -> Cat(s1_baseGhrRaw(MtageGhrT2Len - 2, 0), 1.U(1.W)),
    2.U -> Cat(s1_baseGhrRaw(MtageGhrT2Len - 3, 0), 3.U(2.W))
  ))
  private val s1_ghrRaw      = mtageGhrShiftBlock(s1_ghrPre, io.s1_baseSlotMask, s1_effPredDir)
  private val s1_ghrPost     = MuxLookup(io.s1_macroCondShift, s1_ghrRaw)(Seq(
    1.U -> Cat(s1_ghrRaw(MtageGhrT2Len - 2, 0), 1.U(1.W)),
    2.U -> Cat(s1_ghrRaw(MtageGhrT2Len - 3, 0), 3.U(2.W))
  ))
  private val s2_ghrPost = mtageGhrShiftBlock(s2_ghrPre, io.s2_slotMask, io.s2_dirMask)
  private val s3_ghrPost = mtageGhrShiftBlock(s3_ghrPre, io.s3_slotMask, io.s3_dirMask)

  // Recompute exact post-redirect 28b GHR from checkpointed ghrPre + prefix slots < redirect slot + actual redirect dir
  private val redirGhr = {
    val rMeta     = io.redirect.bits.meta.mtage
    val rCarry    = io.redirect.bits.cfiPc(FetchBlockAlignWidth) =/= rMeta.startPcBit5
    val rPos      = Cat(rCarry, getAlignedInstOffset(io.redirect.bits.cfiPc.unGuard))
    val rSlot     = cfiPosToSlot6(rPos)
    val rSlotOH   = UIntToOH(rSlot, MtageSlots)
    val lowerMask = Mux(rSlot === 0.U, 0.U(MtageSlots.W), (rSlotOH - 1.U)(MtageSlots - 1, 0))
    val effSlots  = (rMeta.slotMask & lowerMask) | Mux(io.redirect.bits.attribute.isConditional, rSlotOH, 0.U)
    val effDirs   = Mux(io.redirect.bits.attribute.isConditional && io.redirect.bits.taken, rSlotOH, 0.U)
    mtageGhrShiftBlock(rMeta.ghrPre, effSlots, effDirs)
  }

  // Phase 3.4 (3.0 GHz STA): forward zero-SRAM-latency s1_baseGhrPost (from uFTB/aBTB base dir, no sramT1/T2 dependency)
  // into s0_ghrDirect & io.s1_nextGhr so ASB tags match 100% bit-exact without any S1-SRAM -> S0-SRAM loop!
  private val s0_ghrDirect = MuxCase(
    ghrReg,
    Seq(
      io.redirect.valid -> redirGhr,
      io.s3_override    -> s3_ghrPost,
      io.s2_override    -> s2_ghrPost,
      s1_fire           -> s1_baseGhrPost
    )
  )
  when(io.enable && (io.redirect.valid || io.s3_override || io.s2_override || s1_fire)) {
    ghrReg := MuxCase(
      ghrReg,
      Seq(
        io.redirect.valid -> redirGhr,
        io.s3_override    -> s3_ghrPost,
        io.s2_override    -> s2_ghrPost,
        s1_fire           -> s1_ghrPost
      )
    )
  }

  io.s0_ghr     := s0_ghrDirect
  io.s1_ghr     := s1_ghrPre
  io.s1_nextGhr := s1_baseGhrPost

  /* --------------------------------------------------------------------------------------------------------------
     2. S0 -> S1 Parallel Lookup & 3:1 Provider Selection (T2 > T1 > uFTB/aBTB Base)
     -------------------------------------------------------------------------------------------------------------- */
  private val s0_pcW   = io.startPc.toUInt(VAddrBits - 1, 2).pad(62)
  private val s0_idxT1 = calcIdxT1(s0_pcW, s0_ghrDirect)
  private val s0_tagT1 = calcTagT1(s0_pcW, s0_ghrDirect)
  private val s0_idxT2 = calcIdxT2(s0_pcW, s0_ghrDirect)
  private val s0_tagT2 = calcTagT2(s0_pcW, s0_ghrDirect)

  sramT1.io.r.apply(s0_fire, s0_idxT1)
  sramT2.io.r.apply(s0_fire, s0_idxT2)

  private val s1_idxT1 = RegEnable(s0_idxT1, s0_fire)
  private val s1_idxT2 = RegEnable(s0_idxT2, s0_fire)
  private val s1_tagT1 = RegEnable(s0_tagT1, s0_fire)
  private val s1_tagT2 = RegEnable(s0_tagT2, s0_fire)

  // Phase 3: 2-Way Set-Associative parallel tag compare (eliminates conflict thrashing on gobmk/sjeng; +15 ps @ N7)
  private val s1_t1Ways = sramT1.io.r.resp.data
  private val s1_t2Ways = sramT2.io.r.resp.data

  private val s1_hitT1W0 = io.enable && (s1_t1Ways(0).tag === s1_tagT1) && (s1_t1Ways(0).tag =/= 0.U)
  private val s1_hitT1W1 = io.enable && (s1_t1Ways(1).tag === s1_tagT1) && (s1_t1Ways(1).tag =/= 0.U)
  private val s1_hitT2W0 = io.enable && (s1_t2Ways(0).tag === s1_tagT2) && (s1_t2Ways(0).tag =/= 0.U)
  private val s1_hitT2W1 = io.enable && (s1_t2Ways(1).tag === s1_tagT2) && (s1_t2Ways(1).tag =/= 0.U)

  private val s1_hitT1    = s1_hitT1W0 || s1_hitT1W1
  private val s1_hitT2    = s1_hitT2W0 || s1_hitT2W1
  private val s1_hitWayT1 = s1_hitT1W1 && !s1_hitT1W0
  private val s1_hitWayT2 = s1_hitT2W1 && !s1_hitT2W0

  private val victimToggle = RegInit(false.B)
  when(s1_fire) {
    victimToggle := !victimToggle
  }
  // Phase 3.4: Empty way first -> single unuseful way -> round-robin toggle (eliminates Way-1 starvation)
  private val s1_t1Empty0 = s1_t1Ways(0).tag === 0.U
  private val s1_t1Empty1 = s1_t1Ways(1).tag === 0.U
  private val s1_allocWayT1 = Mux(
    s1_t1Empty0, false.B,
    Mux(
      s1_t1Empty1, true.B,
      Mux(!s1_t1Ways(0).u && s1_t1Ways(1).u, false.B,
        Mux(s1_t1Ways(0).u && !s1_t1Ways(1).u, true.B, victimToggle))
    )
  )
  private val s1_t2Empty0 = s1_t2Ways(0).tag === 0.U
  private val s1_t2Empty1 = s1_t2Ways(1).tag === 0.U
  private val s1_allocWayT2 = Mux(
    s1_t2Empty0, false.B,
    Mux(
      s1_t2Empty1, true.B,
      Mux(!s1_t2Ways(0).u && s1_t2Ways(1).u, false.B,
        Mux(s1_t2Ways(0).u && !s1_t2Ways(1).u, true.B, !victimToggle))
    )
  )

  private val s1_selWayT1 = Mux(s1_hitT1, s1_hitWayT1, s1_allocWayT1)
  private val s1_selWayT2 = Mux(s1_hitT2, s1_hitWayT2, s1_allocWayT2)
  private val s1_entryT1  = Mux(s1_selWayT1, s1_t1Ways(1), s1_t1Ways(0))
  private val s1_entryT2  = Mux(s1_selWayT2, s1_t2Ways(1), s1_t2Ways(0))

  private val s1_dirT1    = VecInit((0 until MtageSlots).map(s => s1_entryT1.ctr(s)(MtageCtrWidth - 1))).asUInt
  private val s1_dirT2    = VecInit((0 until MtageSlots).map(s => s1_entryT2.ctr(s)(MtageCtrWidth - 1))).asUInt
  // Confidence masks to prevent weak newly-allocated/unvisited 3-bit counters (3/4) from overriding uFTB/aBTB or MainBTB
  private val s1_confT1   = VecInit((0 until MtageSlots).map(s => s1_entryT1.ctr(s) <= 2.U || s1_entryT1.ctr(s) >= 5.U)).asUInt
  private val s1_confT2   = VecInit((0 until MtageSlots).map(s => s1_entryT2.ctr(s) <= 2.U || s1_entryT2.ctr(s) >= 5.U)).asUInt
  // Phase 4fix3: Restore Phase 3.5 u>0 gate before overruling aBTB in S1 (fixes S1 Abtb mispred doubling 0.14%->0.26%)
  private val s1_strongT1 = VecInit((0 until MtageSlots).map { s =>
    val c = s1_entryT1.ctr(s)
    (c === 0.U || c === 7.U) || ((c <= 1.U || c >= 6.U) && (s1_entryT1.u > 0.U))
  }).asUInt
  private val s1_strongT2 = VecInit((0 until MtageSlots).map { s =>
    val c = s1_entryT2.ctr(s)
    (c === 0.U || c === 7.U) || ((c <= 1.U || c >= 6.U) && (s1_entryT2.u > 0.U))
  }).asUInt

  io.s1_provider   := Mux(s1_hitT2, ProvT2, Mux(s1_hitT1, ProvT1, ProvBase))
  io.s1_predDir    := Mux(s1_hitT2, s1_dirT2, Mux(s1_hitT1, s1_dirT1, io.s1_baseDirMask))
  io.s1_predConf   := Mux(s1_hitT2, s1_confT2, Mux(s1_hitT1, s1_confT1, 0.U(MtageSlots.W)))
  io.s1_predStrong := Mux(s1_hitT2, s1_strongT2, Mux(s1_hitT1, s1_strongT1, 0.U(MtageSlots.W)))
  io.s1_mtageHit   := s1_hitT2 || s1_hitT1

  // Pipeline metadata S1 -> S2 -> S3 for checkpointing & 1W training
  private val s1_resMeta = Wire(new SemantageMtageResolveMeta)
  s1_resMeta.idxT1    := s1_idxT1
  s1_resMeta.idxT2    := s1_idxT2
  s1_resMeta.tagT1    := s1_tagT1
  s1_resMeta.tagT2    := s1_tagT2
  s1_resMeta.hitT1    := s1_hitT1
  s1_resMeta.hitT2    := s1_hitT2
  s1_resMeta.wayT1    := s1_selWayT1
  s1_resMeta.wayT2    := s1_selWayT2
  s1_resMeta.provider := io.s1_provider
  s1_resMeta.baseDir  := io.s1_baseDirMask
  s1_resMeta.predDir  := s1_effPredDir
  s1_resMeta.entryT1  := s1_entryT1
  s1_resMeta.entryT2  := s1_entryT2

  private val s2_resMeta  = RegEnable(s1_resMeta, s1_fire)
  private val s3_resMeta  = RegEnable(s2_resMeta, s2_fire)
  private val s2_slotMask = RegEnable(io.s1_baseSlotMask, s1_fire)
  private val s2_predDir  = RegEnable(s1_effPredDir, s1_fire)

  io.redirectMeta.ghrPre      := s3_ghrPre
  io.redirectMeta.slotMask    := RegEnable(Mux(io.s2_override, io.s2_slotMask, s2_slotMask), s2_fire)
  io.redirectMeta.predDir     := RegEnable(Mux(io.s2_override, io.s2_dirMask, s2_predDir), s2_fire)
  io.redirectMeta.startPcBit5 := s3_startPcBit5
  io.resolveMeta              := s3_resMeta

  /* --------------------------------------------------------------------------------------------------------------
     3. Pure Single-Cycle 1W Resolve Training & Periodic Useful-Bit Decay (s1_minitage.sv lines 155-282)
     -------------------------------------------------------------------------------------------------------------- */
  private val t0_fire = io.stageCtrl.t0_fire && io.enable && io.sramResetDone
  private val t0_meta = io.train.meta.mtage

  private val uDecayCnt = RegInit(0.U(MtageUDecayLog2.W))
  private val uDecayPulse = uDecayCnt.andR

  private val t0_slotMaskW  = WireInit(VecInit.fill(MtageSlots)(false.B))
  private val t0_actualDirW = WireInit(VecInit.fill(MtageSlots)(false.B))
  for (b <- io.train.branches) {
    when(b.valid && b.bits.attribute.isConditional) {
      val s = cfiPosToSlot6(b.bits.cfiPosition)
      t0_slotMaskW(s)  := true.B
      t0_actualDirW(s) := b.bits.taken
    }
  }
  private val t0_slotMask  = t0_slotMaskW.asUInt
  private val t0_actualDir = t0_actualDirW.asUInt
  private val t0_hasCond   = t0_slotMask.orR
  private val t0_misp      = ((t0_meta.predDir ^ t0_actualDir) & t0_slotMask).orR

  when(t0_fire && t0_hasCond) {
    uDecayCnt := uDecayCnt + 1.U
  }

  private val t0_t1Dir = VecInit((0 until MtageSlots).map(s => t0_meta.entryT1.ctr(s)(MtageCtrWidth - 1))).asUInt
  private val t0_t2Dir = VecInit((0 until MtageSlots).map(s => t0_meta.entryT2.ctr(s)(MtageCtrWidth - 1))).asUInt
  private val t0_altDir = Mux(t0_meta.provider === ProvT2 && t0_meta.hitT1, t0_t1Dir, t0_meta.baseDir)
  private val t0_provDiffAlt = Mux(
    t0_meta.provider === ProvT2,
    ((t0_t2Dir ^ t0_altDir) & t0_slotMask).orR,
    ((t0_t1Dir ^ t0_altDir) & t0_slotMask).orR
  )

  private val safeTagT1 = Mux(t0_meta.tagT1 === 0.U, 1.U(MtageTagBits.W), t0_meta.tagT1)
  private val safeTagT2 = Mux(t0_meta.tagT2 === 0.U, 1.U(MtageTagBits.W), t0_meta.tagT2)

  private val t1We   = WireDefault(false.B)
  private val t2We   = WireDefault(false.B)
  private val newT1  = WireDefault(t0_meta.entryT1)
  private val newT2  = WireDefault(t0_meta.entryT2)

  when(t0_fire && t0_hasCond) {
    when(t0_meta.provider === ProvT2) {
      t2We := true.B
      for (s <- 0 until MtageSlots) {
        when(t0_slotMask(s)) {
          newT2.ctr(s) := satCtr3Upd(t0_meta.entryT2.ctr(s), t0_actualDir(s))
        }
      }
      when(uDecayPulse) {
        newT2.u := false.B
      }.elsewhen(t0_provDiffAlt) {
        newT2.u := !t0_misp
      }
    }.elsewhen(t0_meta.provider === ProvT1) {
      t1We := true.B
      for (s <- 0 until MtageSlots) {
        when(t0_slotMask(s)) {
          newT1.ctr(s) := satCtr3Upd(t0_meta.entryT1.ctr(s), t0_actualDir(s))
        }
      }
      when(uDecayPulse) {
        newT1.u := false.B
      }.elsewhen(t0_provDiffAlt) {
        newT1.u := !t0_misp
      }
      when(t0_misp) {
        t2We := true.B
        when(!t0_meta.entryT2.u || uDecayPulse) {
          newT2.tag := safeTagT2
          newT2.u   := false.B
          for (s <- 0 until MtageSlots) {
            newT2.ctr(s) := Mux(t0_slotMask(s), Mux(t0_actualDir(s), 4.U, 3.U), Mux(t0_meta.baseDir(s), 4.U, 3.U))
          }
        }.otherwise {
          newT2.u := false.B
        }
      }
    }.otherwise {
      when(t0_misp) {
        when(!t0_meta.entryT1.u || uDecayPulse) {
          t1We      := true.B
          newT1.tag := safeTagT1
          newT1.u   := false.B
          for (s <- 0 until MtageSlots) {
            newT1.ctr(s) := Mux(t0_slotMask(s), Mux(t0_actualDir(s), 4.U, 3.U), Mux(t0_meta.baseDir(s), 4.U, 3.U))
          }
        }.elsewhen(!t0_meta.entryT2.u) {
          t2We      := true.B
          newT2.tag := safeTagT2
          newT2.u   := false.B
          for (s <- 0 until MtageSlots) {
            newT2.ctr(s) := Mux(t0_slotMask(s), Mux(t0_actualDir(s), 4.U, 3.U), Mux(t0_meta.baseDir(s), 4.U, 3.U))
          }
        }.otherwise {
          t1We    := true.B
          t2We    := true.B
          newT1.u := false.B
          newT2.u := false.B
        }
      }
    }
  }

  sramT1.io.w.apply(t1We, newT1, t0_meta.idxT1, Mux(t0_meta.wayT1, "b10".U(2.W), "b01".U(2.W)))
  sramT2.io.w.apply(t2We, newT2, t0_meta.idxT2, Mux(t0_meta.wayT2, "b10".U(2.W), "b01".U(2.W)))

  /* *** Performance Telemetry *** */
  XSPerfAccumulate("semantage_s1_mtage_lookup", s1_fire)
  XSPerfAccumulate("semantage_s1_mtage_hit", s1_fire && io.s1_mtageHit)
  XSPerfAccumulate("semantage_s1_mtage_hit_t1", s1_fire && s1_hitT1 && !s1_hitT2)
  XSPerfAccumulate("semantage_s1_mtage_hit_t2", s1_fire && s1_hitT2)
  XSPerfAccumulate("semantage_s1_mtage_train", t1We || t2We)
}
