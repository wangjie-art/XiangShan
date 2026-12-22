// Copyright (c) 2025-2026 Wangjie & XiangShan Integration
// Licensed under Mulan PSL v2.

package xiangshan.frontend.bpu.semantage

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.XSError
import utility.XSPerfAccumulate
import utility.sram.SRAMTemplate
import xiangshan.frontend.Pc
import xiangshan.frontend.bpu.BpuModule
import xiangshan.frontend.bpu.BranchAttribute

/**
 * Wangjie Rev 4.0 512-Entry Decoded Trace Cache (tc_512_rvi.sv) + 4.125 KiB SPE Semantic Summary Sideband:
 * - Organization : 128 Sets x 4 Ways = 512 Trace Lines (3-bit Binary Tree-PLRU replacement)
 * - Data Array   : Dual 16-uop Power-Gated 1R1W SRAM Sub-Banks (Bank A: 0..15, Bank B: 16..31)
 *                  512 x 32 uops x 32b = 524,288 bits = 64.000 KiB exact; Bank B `re` power-gated when uopCnt <= 16
 * - SPE Sideband : 512 x 66b (4.125 KiB) 1R1W SRAM (`u_spe_sideband`) storing `{sltRdMask[31:0], loadRdMask[31:0], call, ret}`
 *                  for 100% closed-loop SPE provenance coverage on TC-512 hot hits
 * - Coherency    : 512-bit FF valid array (`validFF[128][4]`) for 1-cycle `FENCE.I` / `SFENCE.VMA` flush +
 *                  4-bit `flushEpoch` to squash stale in-flight TFB fills + anti-pollution (`uopCnt >= 2 || hasBranch`)
 */
class SemantageTraceCache(implicit p: Parameters)
    extends BpuModule
    with HasSemantageParameters {

  private class TcTagEntry extends Bundle {
    val fullTag:     UInt = UInt((VAddrBits - 1).W) // Full halfword-aligned startVAddr[VAddrBits-1:1] (zero VA aliasing)
    val endOffset:   UInt = UInt(CfiPositionWidth.W)
    val taken:       Bool = Bool()
    val fsIsOff:     Bool = Bool()
    val numSegs:     UInt = UInt(2.W) // Phase 4: 1=single block, 2=2-Taken macro, 3=3-Taken macro
    val macroHash:   UInt = UInt(8.W) // Phase 4: hash of (seg1Pc, seg2Pc, numSegs)
    val uopCntM1:    UInt = UInt(5.W) // 0..31 -> 1..32 uops
    val hasBr:       Bool = Bool()
    val epoch:       UInt = UInt(TcEpochWidth.W)
  }

  private class TcDataBankEntry extends Bundle {
    val uops: Vec[UInt] = Vec(TcBankUops, UInt(32.W))
  }

  private class TcSpeSidebandEntry extends Bundle {
    val summary: UInt = UInt(TcSpeSumWidth.W) // 66 bits: {sltRdMask[31:0], loadRdMask[31:0], callValid, retValid}
  }

  // Phase 2/4: Compact Pre-Decoded Metadata Bank (isRvcMask + predTakenMask + endOffsets + brAttrs)
  // Enables true front-of-ICache TC Fast Path directly into IBuffer & SPE without InstrBoundary/PreDecode/RvcExpander.
  private class TcMetaBankEntry extends Bundle {
    val isRvcMask:     UInt                 = UInt(TcMaxUops.W)
    val predTakenMask: UInt                 = UInt(TcMaxUops.W)
    val endOffsets:    Vec[UInt]            = Vec(TcMaxUops, UInt(CfiPositionWidth.W))
    val brAttrs:       Vec[BranchAttribute] = Vec(TcMaxUops, new BranchAttribute)
  }

  class SemantageTraceCacheIO extends Bundle {
    val enable:      Bool = Input(Bool())
    val coherencyFlush: Bool = Input(Bool()) // 1-cycle FENCE.I or SFENCE.VMA / SATP coherency flush

    // S0 Lookup Request (from IFU S0 single-block aligned fetch)
    val s0_reqValid:  Bool = Input(Bool())
    val s0_stall:     Bool = Input(Bool())
    val s0_flush:     Bool = Input(Bool())
    val s0_squash:    Bool = Input(Bool()) // Phase 2: squash speculative S0->S1 latch without SRAM-to-SRAM loop
    val s0_startPc:   Pc   = Input(Pc())
    val s0_endOffset: UInt = Input(UInt(CfiPositionWidth.W))
    val s0_taken:     Bool = Input(Bool())
    val s0_fsIsOff:   Bool = Input(Bool())
    val s0_numSegs:   UInt = Input(UInt(2.W))
    val s0_macroHash: UInt = Input(UInt(8.W))

    // Phase 4fix6: Pure-FF F0 6-bit Mini-Tag Shadow Filter (0% false negatives, ~94% miss rejection -> 0-cycle miss penalty)
    val filterPc:     Pc   = Input(Pc())
    val filterEndOff: UInt = Input(UInt(CfiPositionWidth.W))
    val filterTaken:  Bool = Input(Bool())
    val filterMayHit:     Bool = Output(Bool())
    val filterMayHitLe16: Bool = Output(Bool())

    // S1 & S2 Stall/Flush synchronization with IFU pipeline
    val s1_fire:       Bool = Input(Bool())
    val s1_hold:       Bool = Input(Bool()) // Phase 2.5: hold S1 when S1.5 is back-pressured by IBuffer
    val s1_flush:      Bool = Input(Bool())
    val s2_fire:       Bool = Input(Bool())
    val s2_flush:      Bool = Input(Bool())

    // Phase 2.5 (3.0 GHz STA): Registered S1 -> S1.5 pipeline cut for Fast Path (zero Tag-to-Data/FTQ/ICache comb path)
    val fastMode:      Bool = Input(Bool())
    val fastS15Fire:   Bool = Input(Bool())
    val fastS15Hold:   Bool = Input(Bool())
    val fastS15Flush:  Bool = Input(Bool())

    // Pure-FF S1.5 Hit/Count Outputs (3.0 GHz timing-clean FTQ consume & IBuffer prevInstrCount)
    val s15_validOut:    Bool = Output(Bool())
    val s15_hitOut:      Bool = Output(Bool())
    val s15_uopCntM1Out: UInt = Output(UInt(5.W))

    // S1 Early Hit/Count Outputs (retained for telemetry/observability)
    val s1_validOut:   Bool = Output(Bool())
    val s1_hitOut:     Bool = Output(Bool())
    val s1_uopCntM1Out: UInt = Output(UInt(5.W))

    // S2 Trace Cache Hot-Path Output (aligned with IFU S2)
    val s2_respValid:   Bool                  = Output(Bool())
    val s2_hit:         Bool                  = Output(Bool())
    val s2_bankBActive: Bool                  = Output(Bool())
    val s2_uopCntM1:    UInt                  = Output(UInt(5.W))
    val s2_uops:        Vec[UInt]             = Output(Vec(TcMaxUops, UInt(32.W)))
    val s2_isRvcMask:     UInt                  = Output(UInt(TcMaxUops.W))
    val s2_predTakenMask: UInt                  = Output(UInt(TcMaxUops.W))
    val s2_endOffsets:    Vec[UInt]             = Output(Vec(TcMaxUops, UInt(CfiPositionWidth.W)))
    val s2_brAttrs:       Vec[BranchAttribute]  = Output(Vec(TcMaxUops, new BranchAttribute))
    val s2_speSummary:    SemantageTcSpeSummary = Output(new SemantageTcSpeSummary)
    val s1_grantPf:       Bool                  = Output(Bool())

    // TFB / MTFB Commit from IFU S2 Clean Cold-Decoded Block or 2/3-Taken Macro-Block
    val fillValid:         Bool                 = Input(Bool())
    val fillIsMacro:       Bool                 = Input(Bool())
    val fillNumSegs:       UInt                 = Input(UInt(2.W))
    val fillMacroHash:     UInt                 = Input(UInt(8.W))
    val fillStartPc:       Pc                   = Input(Pc())
    val fillEndOffset:     UInt                 = Input(UInt(CfiPositionWidth.W))
    val fillTaken:         Bool                 = Input(Bool())
    val fillFsIsOff:       Bool                 = Input(Bool())
    val fillUopCnt:        UInt                 = Input(UInt(6.W)) // 1..32
    val fillHasBranch:     Bool                 = Input(Bool())
    val fillUops:          Vec[UInt]            = Input(Vec(TcMaxUops, UInt(32.W)))
    val fillIsRvcMask:     UInt                 = Input(UInt(TcMaxUops.W))
    val fillPredTakenMask: UInt                 = Input(UInt(TcMaxUops.W))
    val fillEndOffsets:    Vec[UInt]            = Input(Vec(TcMaxUops, UInt(CfiPositionWidth.W)))
    val fillBrAttrs:       Vec[BranchAttribute] = Input(Vec(TcMaxUops, new BranchAttribute))
    val fillSpeSummary:    UInt                 = Input(UInt(TcSpeSumWidth.W))
  }

  val io: SemantageTraceCacheIO = IO(new SemantageTraceCacheIO)

  private def calcSet(pc: Pc): UInt = {
    val pcW = pc.toUInt(VAddrBits - 1, 2)
    pcW(TcSetBits - 1, 0) ^ pcW(2 * TcSetBits - 1, TcSetBits)
  }
  private def calcFullTag(pc: Pc): UInt = pc.toUInt(VAddrBits - 1, 1)

  // 3-bit Binary Tree-PLRU update & victim decode (matching tc_512_rvi.sv)
  private def plruUpdate(cur: UInt, way: UInt): UInt = {
    val b0 = Mux(way(1), false.B, true.B)
    val b1 = Mux(!way(1), !way(0), cur(1))
    val b2 = Mux(way(1), !way(0), cur(2))
    Cat(b2, b1, b0)
  }

  private def plruVictim(cur: UInt, validWay: UInt): UInt = {
    MuxCase(
      Mux(!cur(0), Mux(cur(1), 1.U(2.W), 0.U(2.W)), Mux(cur(2), 3.U(2.W), 2.U(2.W))),
      Seq(
        (!validWay(0)) -> 0.U(2.W),
        (!validWay(1)) -> 1.U(2.W),
        (!validWay(2)) -> 2.U(2.W),
        (!validWay(3)) -> 3.U(2.W)
      )
    )
  }

  // 512-bit FF valid vector + 6-bit Mini-Tag Shadow Filter + 3-bit Tree-PLRU + 4-bit FENCE.I flush_epoch
  private val validFF    = RegInit(VecInit.fill(TcSets)(0.U(TcWays.W)))
  private val miniTagFF  = Reg(Vec(TcSets, Vec(TcWays, UInt(6.W))))
  private val le16FF     = Reg(Vec(TcSets, Vec(TcWays, Bool())))
  private val plruFF     = RegInit(VecInit.fill(TcSets)(0.U(3.W)))
  private val flushEpoch = RegInit(0.U(TcEpochWidth.W))
  private def calcMiniTag(fullTag: UInt, endOff: UInt, taken: Bool): UInt =
    Cat(fullTag(3, 0) ^ fullTag(7, 4), endOff(1) ^ endOff(0), taken)

  // 4-Way 128-Set 1R1W Tag SRAM
  private val tagSram = Module(new SRAMTemplate(
    new TcTagEntry,
    set = TcSets,
    way = TcWays,
    singlePort = false,
    shouldReset = true,
    holdRead = true,
    bypassWrite = true,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_tc512_tag")
  ))

  // Dual 16-Uop Power-Gated Data SRAM Sub-Banks (512 x 512b x 2 = 64.000 KiB exact)
  private val dataBankA = Module(new SRAMTemplate(
    new TcDataBankEntry,
    set = TcSets * TcWays,
    way = 1,
    singlePort = false,
    shouldReset = false,
    holdRead = true,
    bypassWrite = true,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_tc512_bank_a")
  ))

  private val dataBankB = Module(new SRAMTemplate(
    new TcDataBankEntry,
    set = TcSets * TcWays,
    way = 1,
    singlePort = false,
    shouldReset = false,
    holdRead = true,
    bypassWrite = true,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_tc512_bank_b")
  ))

  // 512 x 66b (4.125 KiB) SPE Semantic Summary Sideband 1R1W SRAM
  private val speSideband = Module(new SRAMTemplate(
    new TcSpeSidebandEntry,
    set = TcSets * TcWays,
    way = 1,
    singlePort = false,
    shouldReset = false,
    holdRead = true,
    bypassWrite = true,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_tc512_spe_sideband")
  ))

  // Phase 2: 512-entry Pre-Decoded Metadata 1R1W SRAM (isRvcMask + endOffsets + brAttrs)
  private val metaBank = Module(new SRAMTemplate(
    new TcMetaBankEntry,
    set = TcSets * TcWays,
    way = 1,
    singlePort = false,
    shouldReset = false,
    holdRead = true,
    bypassWrite = true,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_tc512_meta_bank")
  ))

  private val sramReady = tagSram.io.resetDone

  // Pure-FF F0 Presence Filter: 0% false negatives (guaranteed match for every valid entry), ~94% miss filtering
  private val filterSet     = calcSet(io.filterPc)
  private val filterFullTag = calcFullTag(io.filterPc)
  private val filterMiniTag = calcMiniTag(filterFullTag, io.filterEndOff, io.filterTaken)
  io.filterMayHit := io.enable && sramReady && !io.coherencyFlush && VecInit((0 until TcWays).map { w =>
    validFF(filterSet)(w) && (miniTagFF(filterSet)(w) === filterMiniTag)
  }).asUInt.orR
  io.filterMayHitLe16 := io.enable && sramReady && !io.coherencyFlush && VecInit((0 until TcWays).map { w =>
    validFF(filterSet)(w) && (miniTagFF(filterSet)(w) === filterMiniTag) && le16FF(filterSet)(w)
  }).asUInt.orR

  /* --------------------------------------------------------------------------------------------------------------
     1. Stage 0: Tag SRAM Read + Capture Start Epoch for TFB
     -------------------------------------------------------------------------------------------------------------- */
  private val s0_doRead   = io.enable && sramReady && io.s0_reqValid && !io.s0_stall && !io.s1_hold && !io.s0_flush && !io.coherencyFlush
  private val s0_set      = calcSet(io.s0_startPc)
  private val s0_fullTag  = calcFullTag(io.s0_startPc)
  private val fillSet     = calcSet(io.fillStartPc)
  private val fillFullTag = calcFullTag(io.fillStartPc)
  private val fillDoWrite = Wire(Bool())

  // Exact 4-way deduplication wires for pending Macro-Block MTFB commit (zero extra SRAM ports)
  private val macroCheckS0    = Wire(Bool())
  private val macroPendSetW   = Wire(UInt(TcSetBits.W))
  private val wSetW           = Wire(UInt(TcSetBits.W))
  private val wFullTagW       = Wire(UInt((VAddrBits - 1).W))
  private val wEndOffsetW     = Wire(UInt(CfiPositionWidth.W))
  private val wTakenW         = Wire(Bool())
  private val wFsIsOffW       = Wire(Bool())
  private val wNumSegsW       = Wire(UInt(2.W))
  private val wMacroHashW     = Wire(UInt(8.W))

  tagSram.io.r.apply(s0_doRead || macroCheckS0, Mux(s0_doRead, s0_set, macroPendSetW))

  // Snoop concurrent TFB / MTFB commit against S0/S1 in-flight lookups so tight loops or stalls
  // can never allocate a duplicate way for the same key.
  private val s0_sameAsFill = fillDoWrite &&
    (s0_set === wSetW) &&
    (s0_fullTag === wFullTagW) &&
    (io.s0_endOffset === wEndOffsetW) &&
    (io.s0_taken === wTakenW) &&
    (io.s0_fsIsOff === wFsIsOffW) &&
    (io.s0_numSegs === wNumSegsW) &&
    (io.s0_macroHash === wMacroHashW)

  private val s1_validQ     = RegInit(false.B)
  private val s1_dupFilledQ = RegInit(false.B)
  private val s1_setQ       = RegEnable(s0_set, s0_doRead)
  private val s1_startPcQ   = RegEnable(io.s0_startPc, s0_doRead)
  private val s1_fullTagQ   = RegEnable(s0_fullTag, s0_doRead)
  private val s1_endOffsetQ = RegEnable(io.s0_endOffset, s0_doRead)
  private val s1_takenQ     = RegEnable(io.s0_taken, s0_doRead)
  private val s1_fsIsOffQ   = RegEnable(io.s0_fsIsOff, s0_doRead)
  private val s1_numSegsQ   = RegEnable(io.s0_numSegs, s0_doRead)
  private val s1_macroHashQ = RegEnable(io.s0_macroHash, s0_doRead)
  private val s1_startEpoch = RegEnable(flushEpoch, s0_doRead)

  private val s1_sameAsFill = s1_validQ && fillDoWrite &&
    (s1_setQ === wSetW) &&
    (s1_fullTagQ === wFullTagW) &&
    (s1_endOffsetQ === wEndOffsetW) &&
    (s1_takenQ === wTakenW) &&
    (s1_fsIsOffQ === wFsIsOffW) &&
    (s1_numSegsQ === wNumSegsW) &&
    (s1_macroHashQ === wMacroHashW)

  when(io.coherencyFlush || io.s1_flush) {
    s1_validQ     := false.B
    s1_dupFilledQ := false.B
  }.elsewhen(io.s1_hold) {
    // Hold S1 entry cleanly while IBuffer is back-pressured (tagSram has holdRead = true)
    when(s1_sameAsFill) {
      s1_dupFilledQ := true.B
    }
  }.elsewhen(s0_doRead) {
    s1_validQ     := !io.s0_squash
    s1_dupFilledQ := s0_sameAsFill
  }.elsewhen(io.s1_fire || io.fastMode) {
    s1_validQ     := false.B
    s1_dupFilledQ := false.B
  }.elsewhen(s1_sameAsFill) {
    s1_dupFilledQ := true.B
  }

  /* --------------------------------------------------------------------------------------------------------------
     2. Stage 1: 4-Way Tag + Boundary + Macro + Epoch Compare & Power-Gated Data Bank A/B + SPE Sideband Read
     -------------------------------------------------------------------------------------------------------------- */
  private val s1_tags     = tagSram.io.r.resp.data
  private val s1_validVec = validFF(s1_setQ)

  private val s1_wayHits = VecInit((0 until TcWays).map { w =>
    s1_validQ && !io.coherencyFlush &&
    s1_validVec(w) &&
    (s1_tags(w).epoch === flushEpoch) &&
    (s1_tags(w).fullTag === s1_fullTagQ) &&
    (s1_tags(w).endOffset === s1_endOffsetQ) &&
    (s1_tags(w).taken === s1_takenQ) &&
    (s1_tags(w).fsIsOff === s1_fsIsOffQ) &&
    (s1_tags(w).numSegs === s1_numSegsQ) &&
    (s1_tags(w).macroHash === s1_macroHashQ)
  })

  private val s1_anyHit    = s1_wayHits.asUInt.orR
  private val s1_hitWayOH  = PriorityEncoderOH(s1_wayHits)
  private val s1_hitWay    = OHToUInt(s1_hitWayOH)
  private val s1_hitEntry  = Mux1H(s1_hitWayOH, s1_tags)
  private val s1_uopCntM1  = s1_hitEntry.uopCntM1
  private val s1_needBankB = s1_anyHit && s1_uopCntM1(4) // Power-gate Bank B when uopCnt <= 16!
  private val s1_lineAddr  = Cat(s1_setQ, s1_hitWay)

  // Phase 2.5 (3.0 GHz STA): Stage 1.5 registers latch S1 Tag Compare result cleanly before Data/Meta/SPE SRAM read
  private val s15_validQ    = RegInit(false.B)
  private val s15_hitQ      = RegInit(false.B)
  private val s15_lineAddrQ = RegInit(0.U(TcLineBits.W))
  private val s15_uopCntM1Q = RegInit(0.U(5.W))
  private val s15_needBankB = RegInit(false.B)
  private val s15_setQ      = RegInit(0.U(TcSetBits.W))
  private val s15_hitWayQ   = RegInit(0.U(TcWayBits.W))
  private val s15_startPcQ  = RegInit(0.U.asTypeOf(Pc()))

  when(io.coherencyFlush || io.fastS15Flush || !io.fastMode) {
    s15_validQ := false.B
    s15_hitQ   := false.B
  }.elsewhen(io.fastS15Hold) {
    // Hold registered S1.5 hit cleanly while IBuffer is back-pressured
  }.elsewhen(s1_validQ && !io.s1_flush) {
    s15_validQ    := true.B
    s15_hitQ      := s1_anyHit
    s15_lineAddrQ := s1_lineAddr
    s15_uopCntM1Q := s1_uopCntM1
    s15_needBankB := s1_needBankB
    s15_setQ      := s1_setQ
    s15_hitWayQ   := s1_hitWay
    s15_startPcQ  := s1_startPcQ
  }.otherwise {
    s15_validQ := false.B
    s15_hitQ   := false.B
  }

  private val coldDataReadEn = !io.fastMode && s1_anyHit && io.s1_fire && !io.s1_flush && !io.coherencyFlush
  private val fastDataReadEn = io.fastMode && s15_validQ && s15_hitQ && io.fastS15Fire && !io.fastS15Flush && !io.coherencyFlush
  private val dataReadEn     = coldDataReadEn || fastDataReadEn
  private val dataReadBankB  = Mux(io.fastMode, fastDataReadEn && s15_needBankB, coldDataReadEn && s1_needBankB)
  private val dataReadAddr   = Mux(io.fastMode, s15_lineAddrQ, s1_lineAddr)

  dataBankA.io.r.apply(dataReadEn, dataReadAddr)
  dataBankB.io.r.apply(dataReadBankB, dataReadAddr)
  speSideband.io.r.apply(dataReadEn, dataReadAddr)
  metaBank.io.r.apply(dataReadEn, dataReadAddr)

  io.s15_validOut    := io.enable && s15_validQ && !io.coherencyFlush
  io.s15_hitOut      := io.enable && s15_validQ && s15_hitQ && !io.coherencyFlush
  io.s15_uopCntM1Out := s15_uopCntM1Q

  io.s1_validOut   := io.enable && s1_validQ && !io.coherencyFlush
  io.s1_hitOut     := io.enable && s1_validQ && s1_anyHit && !io.coherencyFlush
  io.s1_uopCntM1Out := s1_uopCntM1
  io.s1_grantPf    := io.enable && (!s1_validQ || s1_anyHit) && !io.coherencyFlush

  /* --------------------------------------------------------------------------------------------------------------
     3. Stage 2: Deliver Pre-Expanded 32-bit RVI Uops + 66-bit Closed-Loop SPE Summary Sideband
     -------------------------------------------------------------------------------------------------------------- */
  private val s2_validQ     = RegInit(false.B)
  private val s2_fromColdQ  = RegInit(false.B)
  private val s2_hitQ       = RegInit(false.B)
  private val s2_dupFilledQ = RegInit(false.B)
  private val s2_bankBEnQ   = RegInit(false.B)
  private val s2_uopCntM1Q  = RegInit(0.U(5.W))
  private val s2_startPcQ   = RegInit(0.U.asTypeOf(Pc()))
  private val s2_endOffsetQ = RegInit(0.U(CfiPositionWidth.W))
  private val s2_takenQ     = RegInit(false.B)
  private val s2_fsIsOffQ   = RegInit(false.B)
  private val s2_numSegsQ   = RegInit(1.U(2.W))
  private val s2_macroHashQ = RegInit(0.U(8.W))
  private val s2_startEpoch = RegInit(0.U(TcEpochWidth.W))

  when(io.s2_flush) {
    s2_validQ     := false.B
    s2_fromColdQ  := false.B
    s2_hitQ       := false.B
    s2_dupFilledQ := false.B
  }.elsewhen(io.fastMode && io.fastS15Fire && !io.fastS15Flush && !io.coherencyFlush) {
    s2_validQ     := s15_validQ
    s2_fromColdQ  := false.B
    s2_hitQ       := s15_hitQ
    s2_dupFilledQ := false.B
    s2_bankBEnQ   := s15_needBankB
    s2_uopCntM1Q  := s15_uopCntM1Q
    s2_startPcQ   := s15_startPcQ
  }.elsewhen(!io.fastMode && io.s1_fire && !io.s1_flush && !io.coherencyFlush) {
    s2_validQ     := s1_validQ
    s2_fromColdQ  := s1_validQ
    s2_hitQ       := s1_anyHit
    s2_dupFilledQ := s1_dupFilledQ || s1_sameAsFill
    s2_bankBEnQ   := s1_needBankB
    s2_uopCntM1Q  := s1_uopCntM1
    s2_startPcQ   := s1_startPcQ
    s2_endOffsetQ := s1_endOffsetQ
    s2_takenQ     := s1_takenQ
    s2_fsIsOffQ   := s1_fsIsOffQ
    s2_numSegsQ   := s1_numSegsQ
    s2_macroHashQ := s1_macroHashQ
    s2_startEpoch := s1_startEpoch
  }.elsewhen(io.s2_fire) {
    s2_validQ     := false.B
    s2_fromColdQ  := false.B
    s2_hitQ       := false.B
    s2_dupFilledQ := false.B
  }

  // Keep already-latched S2 data intact unless io.s2_flush fires (prevents desyncing IBuffer enqPtr on delayed coherencyFlush)
  private val s2_hitOut  = io.enable && s2_validQ && s2_hitQ
  private val s2_bankA   = dataBankA.io.r.resp.data(0).uops
  private val s2_bankB   = dataBankB.io.r.resp.data(0).uops
  private val s2_metaOut = metaBank.io.r.resp.data(0)
  private val s2_speBits = speSideband.io.r.resp.data(0).summary

  io.s2_respValid     := io.enable && s2_validQ
  io.s2_hit           := s2_hitOut
  io.s2_bankBActive   := s2_hitOut && s2_bankBEnQ
  io.s2_uopCntM1      := s2_uopCntM1Q
  io.s2_isRvcMask     := Mux(s2_hitOut, s2_metaOut.isRvcMask, 0.U)
  io.s2_predTakenMask := Mux(s2_hitOut, s2_metaOut.predTakenMask, 0.U)
  io.s2_endOffsets    := Mux(s2_hitOut, s2_metaOut.endOffsets, 0.U.asTypeOf(Vec(TcMaxUops, UInt(CfiPositionWidth.W))))
  io.s2_brAttrs       := Mux(s2_hitOut, s2_metaOut.brAttrs, 0.U.asTypeOf(Vec(TcMaxUops, new BranchAttribute)))

  for (k <- 0 until TcBankUops) {
    io.s2_uops(k)              := Mux(s2_hitOut, s2_bankA(k), 0.U)
    io.s2_uops(TcBankUops + k) := Mux(s2_hitOut && s2_bankBEnQ, s2_bankB(k), 0.U)
  }

  io.s2_speSummary.valid      := s2_hitOut
  io.s2_speSummary.blockStart := s2_startPcQ
  io.s2_speSummary.sltRdMask  := Mux(s2_hitOut, s2_speBits(65, 34), 0.U)
  io.s2_speSummary.loadRdMask := Mux(s2_hitOut, s2_speBits(33, 2), 0.U)
  io.s2_speSummary.callValid  := s2_hitOut && s2_speBits(1)
  io.s2_speSummary.retValid   := s2_hitOut && s2_speBits(0)

  /* --------------------------------------------------------------------------------------------------------------
     4. TFB / MTFB Commit & 1-Cycle FENCE.I / SFENCE.VMA Coherency Flush
     -------------------------------------------------------------------------------------------------------------- */
  // 1-entry exact 4-way deduplicating pending buffer for Macro-Block MTFB commits.
  // Eliminates multi-way hit duplicates mathematically with zero extra SRAM ports:
  //   - Enqueue macro fill into macroPend* (never writes tagSram directly)
  //   - On an idle tagSram read cycle, read all 4 ways of macroPendSet
  //   - Next cycle, compare all 4 ways against the exact full key; write ONLY if no way matches!
  private val lastMacroFillValid   = RegInit(false.B)
  private val lastMacroFillTag     = RegInit(0.U((VAddrBits - 1).W))
  private val lastMacroFillNumSegs = RegInit(0.U(2.W))
  private val lastMacroFillHash    = RegInit(0.U(8.W))
  private val lastMacroFillEpoch   = RegInit(0.U(TcEpochWidth.W))
  private val macroDupHit = lastMacroFillValid &&
    (lastMacroFillEpoch === flushEpoch) &&
    (lastMacroFillTag === fillFullTag) &&
    (lastMacroFillNumSegs === io.fillNumSegs) &&
    (lastMacroFillHash === io.fillMacroHash)

  private val macroPendValid         = RegInit(false.B)
  private val macroCheckS1Valid      = RegInit(false.B)
  private val macroPendSet           = RegInit(0.U(TcSetBits.W))
  private val macroPendFullTag       = RegInit(0.U((VAddrBits - 1).W))
  private val macroPendEndOffset     = RegInit(0.U(CfiPositionWidth.W))
  private val macroPendTaken         = RegInit(false.B)
  private val macroPendFsIsOff       = RegInit(false.B)
  private val macroPendNumSegs       = RegInit(0.U(2.W))
  private val macroPendHash          = RegInit(0.U(8.W))
  private val macroPendEpoch         = RegInit(0.U(TcEpochWidth.W))
  private val macroPendUopCnt        = RegInit(0.U(6.W))
  private val macroPendHasBr         = RegInit(false.B)
  private val macroPendUops          = Reg(Vec(TcMaxUops, UInt(32.W)))
  private val macroPendIsRvcMask     = RegInit(0.U(TcMaxUops.W))
  private val macroPendPredTakenMask = RegInit(0.U(TcMaxUops.W))
  private val macroPendEndOffsets    = Reg(Vec(TcMaxUops, UInt(CfiPositionWidth.W)))
  private val macroPendBrAttrs       = Reg(Vec(TcMaxUops, new BranchAttribute))
  private val macroPendSpeSummary    = RegInit(0.U(TcSpeSumWidth.W))

  macroPendSetW := macroPendSet

  private val macroCheckAnyHit = VecInit((0 until TcWays).map { w =>
    val t = tagSram.io.r.resp.data(w)
    validFF(macroPendSet)(w) &&
      (t.epoch === flushEpoch) &&
      (t.fullTag === macroPendFullTag) &&
      (t.endOffset === macroPendEndOffset) &&
      (t.taken === macroPendTaken) &&
      (t.fsIsOff === macroPendFsIsOff) &&
      (t.numSegs === macroPendNumSegs) &&
      (t.macroHash === macroPendHash)
  }).asUInt.orR

  private val macroCommitWrite = io.enable && sramReady && !io.coherencyFlush &&
    macroPendValid && macroCheckS1Valid && (macroPendEpoch === flushEpoch) && !macroCheckAnyHit

  // Require verified S0->S1->S2 cold single-block lookup key match for normal fills
  private val fillKeyMatch = s2_validQ && s2_fromColdQ &&
    (s2_numSegsQ === 1.U) && (s2_macroHashQ === 0.U) &&
    (calcFullTag(s2_startPcQ) === fillFullTag) &&
    (s2_endOffsetQ === io.fillEndOffset) &&
    (s2_takenQ === io.fillTaken) &&
    (s2_fsIsOffQ === io.fillFsIsOff)
  private val fillEpochOk  = (s2_startEpoch === flushEpoch) && !io.coherencyFlush
  // Anti-pollution: require >= 2 uops or at least one branch in the trace, and valid count within 1..32
  private val fillCountOk  = (io.fillUopCnt >= 1.U) && (io.fillUopCnt <= TcMaxUops.U)
  private val fillAntiPoll = (io.fillUopCnt >= 2.U) || io.fillHasBranch
  private val normalFillOk = !io.fillIsMacro && fillKeyMatch && !s2_hitOut && !s2_dupFilledQ && fillEpochOk
  private val normalFillWrite = io.enable && sramReady && io.fillValid && normalFillOk &&
    fillCountOk && fillAntiPoll && !macroCommitWrite
  private val macroEnqOk = io.enable && sramReady && io.fillValid && io.fillIsMacro &&
    !io.coherencyFlush && !macroDupHit && (io.fillNumSegs >= 2.U) && fillCountOk && fillAntiPoll && !macroPendValid

  fillDoWrite := macroCommitWrite || normalFillWrite
  macroCheckS0 := io.enable && sramReady && !io.coherencyFlush &&
    macroPendValid && !macroCheckS1Valid && (macroPendEpoch === flushEpoch) &&
    !s0_doRead && !s1_validQ && !io.s1_hold && !fillDoWrite

  private val fillDupSkip = io.enable && sramReady && io.fillValid &&
    ((!io.fillIsMacro && fillKeyMatch && !s2_hitOut && s2_dupFilledQ && fillEpochOk) ||
      (io.fillIsMacro && macroDupHit) ||
      (macroPendValid && macroCheckS1Valid && macroCheckAnyHit))
  private val fillSquashed = io.enable && io.fillValid && !io.fillIsMacro && !s2_hitOut && !fillEpochOk

  wSetW       := Mux(macroCommitWrite, macroPendSet, fillSet)
  wFullTagW   := Mux(macroCommitWrite, macroPendFullTag, fillFullTag)
  wEndOffsetW := Mux(macroCommitWrite, macroPendEndOffset, io.fillEndOffset)
  wTakenW     := Mux(macroCommitWrite, macroPendTaken, io.fillTaken)
  wFsIsOffW   := Mux(macroCommitWrite, macroPendFsIsOff, io.fillFsIsOff)
  wNumSegsW   := Mux(macroCommitWrite, macroPendNumSegs, 1.U(2.W))
  wMacroHashW := Mux(macroCommitWrite, macroPendHash, 0.U(8.W))

  private val wUopCntW        = Mux(macroCommitWrite, macroPendUopCnt, io.fillUopCnt)
  private val wHasBrW         = Mux(macroCommitWrite, macroPendHasBr, io.fillHasBranch)
  private val wUopsW          = Mux(macroCommitWrite, macroPendUops, io.fillUops)
  private val wIsRvcMaskW     = Mux(macroCommitWrite, macroPendIsRvcMask, io.fillIsRvcMask)
  private val wPredTakenMaskW = Mux(macroCommitWrite, macroPendPredTakenMask, io.fillPredTakenMask)
  private val wEndOffsetsW    = Mux(macroCommitWrite, macroPendEndOffsets, io.fillEndOffsets)
  private val wBrAttrsW       = Mux(macroCommitWrite, macroPendBrAttrs, io.fillBrAttrs)
  private val wSpeSummaryW    = Mux(macroCommitWrite, macroPendSpeSummary, io.fillSpeSummary)

  private val s1SameSetHit     = s1_validQ && s1_anyHit && io.s1_fire && !io.s1_flush && (wSetW === s1_setQ)
  private val effPlruForVictim = Mux(s1SameSetHit, plruUpdate(plruFF(wSetW), s1_hitWay), plruFF(wSetW))
  private val fillVictimWay    = plruVictim(effPlruForVictim, validFF(wSetW))
  private val fillLineAddr     = Cat(wSetW, fillVictimWay)
  private val fillCntM1        = (wUopCntW - 1.U)(4, 0)

  private val fillTagEntry = Wire(new TcTagEntry)
  fillTagEntry.fullTag   := wFullTagW
  fillTagEntry.endOffset := wEndOffsetW
  fillTagEntry.taken     := wTakenW
  fillTagEntry.fsIsOff   := wFsIsOffW
  fillTagEntry.numSegs   := wNumSegsW
  fillTagEntry.macroHash := wMacroHashW
  fillTagEntry.uopCntM1  := fillCntM1
  fillTagEntry.hasBr     := wHasBrW
  fillTagEntry.epoch     := flushEpoch

  private val fillBankAEntry = Wire(new TcDataBankEntry)
  private val fillBankBEntry = Wire(new TcDataBankEntry)
  for (k <- 0 until TcBankUops) {
    fillBankAEntry.uops(k) := wUopsW(k)
    fillBankBEntry.uops(k) := wUopsW(TcBankUops + k)
  }

  private val fillSpeEntry = Wire(new TcSpeSidebandEntry)
  fillSpeEntry.summary := wSpeSummaryW

  private val fillMetaEntry = Wire(new TcMetaBankEntry)
  fillMetaEntry.isRvcMask     := wIsRvcMaskW
  fillMetaEntry.predTakenMask := wPredTakenMaskW
  fillMetaEntry.endOffsets    := wEndOffsetsW
  fillMetaEntry.brAttrs       := wBrAttrsW

  tagSram.io.w.apply(fillDoWrite, fillTagEntry, wSetW, UIntToOH(fillVictimWay, TcWays))
  dataBankA.io.w.apply(fillDoWrite, fillBankAEntry, fillLineAddr, 1.U(1.W))
  dataBankB.io.w.apply(fillDoWrite && fillCntM1(4), fillBankBEntry, fillLineAddr, 1.U(1.W))
  speSideband.io.w.apply(fillDoWrite, fillSpeEntry, fillLineAddr, 1.U(1.W))
  metaBank.io.w.apply(fillDoWrite, fillMetaEntry, fillLineAddr, 1.U(1.W))

  when(io.coherencyFlush) {
    validFF.foreach(_ := 0.U)
    flushEpoch         := flushEpoch + 1.U
    lastMacroFillValid := false.B
    macroPendValid     := false.B
    macroCheckS1Valid  := false.B
  }.otherwise {
    when(!io.fastMode && s1_validQ && s1_anyHit && io.s1_fire && !io.s1_flush) {
      plruFF(s1_setQ) := plruUpdate(plruFF(s1_setQ), s1_hitWay)
    }.elsewhen(io.fastMode && s15_validQ && s15_hitQ && io.fastS15Fire && !io.fastS15Flush) {
      plruFF(s15_setQ) := plruUpdate(plruFF(s15_setQ), s15_hitWayQ)
    }
    when(fillDoWrite) {
      validFF(wSetW)                  := validFF(wSetW) | UIntToOH(fillVictimWay, TcWays)
      miniTagFF(wSetW)(fillVictimWay) := calcMiniTag(wFullTagW, wEndOffsetW, wTakenW)
      le16FF(wSetW)(fillVictimWay)    := !fillCntM1(4)
      plruFF(wSetW)                   := plruUpdate(effPlruForVictim, fillVictimWay)
    }
    // Macro pending-check state transitions
    when(macroCheckS1Valid) {
      macroCheckS1Valid := false.B
      macroPendValid    := false.B
      when(macroCommitWrite) {
        lastMacroFillValid   := true.B
        lastMacroFillTag     := macroPendFullTag
        lastMacroFillNumSegs := macroPendNumSegs
        lastMacroFillHash    := macroPendHash
        lastMacroFillEpoch   := flushEpoch
      }
    }.elsewhen(macroCheckS0) {
      macroCheckS1Valid := true.B
    }.elsewhen(macroPendValid && (macroPendEpoch =/= flushEpoch)) {
      macroPendValid := false.B
    }.elsewhen(macroEnqOk) {
      macroPendValid         := true.B
      macroPendSet           := fillSet
      macroPendFullTag       := fillFullTag
      macroPendEndOffset     := io.fillEndOffset
      macroPendTaken         := io.fillTaken
      macroPendFsIsOff       := io.fillFsIsOff
      macroPendNumSegs       := io.fillNumSegs
      macroPendHash          := io.fillMacroHash
      macroPendEpoch         := flushEpoch
      macroPendUopCnt        := io.fillUopCnt
      macroPendHasBr         := io.fillHasBranch
      macroPendUops          := io.fillUops
      macroPendIsRvcMask     := io.fillIsRvcMask
      macroPendPredTakenMask := io.fillPredTakenMask
      macroPendEndOffsets    := io.fillEndOffsets
      macroPendBrAttrs       := io.fillBrAttrs
      macroPendSpeSummary    := io.fillSpeSummary
    }
  }

  XSError(s1_validQ && PopCount(s1_wayHits) > 1.U, "SemantageTraceCache multi-way hit!")

  /* *** Performance Telemetry (matching tc_512_rvi.sv) *** */
  private val s2_counted = io.s2_respValid && io.s2_fire && !io.s2_flush
  XSPerfAccumulate("semantage_tc_lookup", s2_counted)
  XSPerfAccumulate("semantage_tc_hit", s2_counted && io.s2_hit)
  XSPerfAccumulate("semantage_tc_miss", s2_counted && !io.s2_hit)
  XSPerfAccumulate("semantage_tc_bank_b_active", s2_counted && io.s2_bankBActive)
  XSPerfAccumulate("semantage_tc_spe_sideband_hit", s2_counted && io.s2_speSummary.valid)
  XSPerfAccumulate("semantage_tc_tfb_commit", fillDoWrite)
  XSPerfAccumulate("semantage_tc_tfb_dup_skip", fillDupSkip)
  XSPerfAccumulate("semantage_tc_tfb_squash", fillSquashed)
  XSPerfAccumulate("semantage_tc_fence_flush", io.coherencyFlush)
}
