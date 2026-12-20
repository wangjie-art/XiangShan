// Copyright (c) 2025-2026 Wangjie & XiangShan Integration
// Licensed under Mulan PSL v2.

package xiangshan.frontend.bpu.semantage

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.XSPerfAccumulate
import xiangshan.frontend.Pc
import xiangshan.frontend.bpu.BpuModule
import xiangshan.frontend.bpu.BpuTrain
import xiangshan.frontend.bpu.HalfAlignHelper
import xiangshan.frontend.bpu.Prediction
import xiangshan.frontend.bpu.StageCtrl

class SemantageLoopEntry(tagWidth: Int, iterWidth: Int, confWidth: Int, ageWidth: Int) extends Bundle {
  val valid:     Bool = Bool()
  val specValid: Bool = Bool() // synchronized speculative iteration state (cleared on redirect until next clean exit)
  val tag:       UInt = UInt(tagWidth.W)
  val pastIter:  UInt = UInt(iterWidth.W)
  val currIter:  UInt = UInt(iterWidth.W) // architectural iteration counter (updated at resolve T0)
  val specIter:  UInt = UInt(iterWidth.W) // speculative iteration counter (updated at predict S2)
  val conf:      UInt = UInt(confWidth.W)
  val age:       UInt = UInt(ageWidth.W)
  val dir:       Bool = Bool() // repeating in-loop branch direction (usually taken = true)
}

/**
 * Wangjie SEMANTAGE Trimmed 4-Way Skewed-Associative Loop Override Predictor (semantage_loop.sv):
 * - 64 entries (16 sets x 4 skewed ways)
 * - Speculative iteration tracking (`specIter` updated in S2, invalidated on redirect, re-synced on clean exit)
 * - High-confidence (conf == 4'hF && specValid) override of fixed-trip inner loop exit branches in BPU S2/S3
 */
class SemantageLoop(implicit p: Parameters)
    extends BpuModule
    with HasSemantageParameters
    with HalfAlignHelper {

  class SemantageLoopIO extends Bundle {
    val enable:        Bool                   = Input(Bool())
    val stageCtrl:     StageCtrl              = Input(new StageCtrl)
    val redirectValid: Bool                   = Input(Bool())
    val s2_flush:      Bool                   = Input(Bool())
    val s3_override:   Bool                   = Input(Bool())
    val s1_startPc:    Pc                     = Input(Pc())
    val s1_positions:  Vec[UInt]              = Input(Vec(NumBtbResultEntries, UInt(CfiPositionWidth.W)))
    val s2_mbtbRes:      Vec[Valid[Prediction]] = Input(Vec(NumBtbResultEntries, Valid(new Prediction)))
    val s2_nonLoopTaken: Vec[Bool]              = Input(Vec(NumBtbResultEntries, Bool()))
    val train:           BpuTrain               = Input(new BpuTrain)

    val loopValidVec: Vec[Bool]         = Output(Vec(NumBtbResultEntries, Bool()))
    val loopTakenVec: Vec[Bool]         = Output(Vec(NumBtbResultEntries, Bool()))
    val meta:         SemantageLoopMeta = Output(new SemantageLoopMeta)
  }

  val io: SemantageLoopIO = IO(new SemantageLoopIO)

  private val setBits = log2Ceil(LoopSets) // 4 bits for 16 sets
  private val maxConf = ((1 << LoopConfWidth) - 1).U(LoopConfWidth.W)
  private val armConf = 12.U(LoopConfWidth.W) // 4 consecutive stable trip counts arm override
  private val minTrip = 3.U(LoopIterWidth.W)  // Phase 4fix8: recover 3-trip inner loops (bwaves/astar) guarded by armConf=12
  private val maxAge  = ((1 << LoopAgeWidth) - 1).U(LoopAgeWidth.W)

  private val table = RegInit(
    VecInit.fill(LoopWays)(
      VecInit.fill(LoopSets)(
        0.U.asTypeOf(new SemantageLoopEntry(LoopTagWidth, LoopIterWidth, LoopConfWidth, LoopAgeWidth))
      )
    )
  )

  // Skewed set indices matching semantage_loop.sv
  private def skewSetIdx(cfiPc: UInt, way: Int): UInt = {
    val base = cfiPc(setBits + 1, 2)
    val hi1  = cfiPc(2 * setBits + 1, setBits + 2)
    val hi2  = cfiPc(3 * setBits + 1, 2 * setBits + 2)
    way match {
      case 0 => base
      case 1 => base ^ hi1
      case 2 => base ^ hi2
      case _ => base ^ Cat(hi1(setBits - 2, 0), hi1(setBits - 1)) ^ hi2
    }
  }

  private def loopTag(cfiPc: UInt): UInt =
    cfiPc(LoopTagWidth + setBits + 1, setBits + 2) ^ cfiPc(LoopTagWidth + setBits + 7, setBits + 8)

  /* --------------------------------------------------------------------------------------------------------------
     Predict Stage S1 -> S2 (with Speculative specIter Tracking)
     -------------------------------------------------------------------------------------------------------------- */
  private val s1_fire = io.stageCtrl.s1_fire && io.enable
  private val s2_fire = io.stageCtrl.s2_fire && io.enable

  private val s1_hitVec  = Wire(Vec(NumBtbResultEntries, Bool()))
  private val s1_ovrVec  = Wire(Vec(NumBtbResultEntries, Bool()))
  private val s1_predVec = Wire(Vec(NumBtbResultEntries, Bool()))
  private val s1_wayVec  = Wire(Vec(NumBtbResultEntries, UInt(log2Ceil(LoopWays).W)))
  private val s1_setVec  = Wire(Vec(NumBtbResultEntries, UInt(setBits.W)))

  // Forward wires for S2->S1 speculative specIter bypass on tight back-to-back loops
  private val s2_willIncSpec  = Wire(Bool())
  private val s2_incWay       = Wire(UInt(log2Ceil(LoopWays).W))
  private val s2_incSet       = Wire(UInt(setBits.W))
  private val s2_nextSpecIter = Wire(UInt(LoopIterWidth.W))

  for (i <- 0 until NumBtbResultEntries) {
    val cfiPc = getCfiPcFromPosition(io.s1_startPc, io.s1_positions(i)).toUInt
    val tag   = loopTag(cfiPc)
    val sets  = VecInit((0 until LoopWays).map(w => skewSetIdx(cfiPc, w)))
    val wayEntries = VecInit((0 until LoopWays).map { w =>
      table(w)(sets(w))
    })
    val wayHits = VecInit((0 until LoopWays).map { w =>
      wayEntries(w).valid && wayEntries(w).tag === tag
    })
    val hitOH  = PriorityEncoderOH(wayHits)
    val hit    = wayHits.asUInt.orR
    val entry  = Mux1H(hitOH, wayEntries)
    val selWay = OHToUInt(hitOH)
    val selSet = Mux1H(hitOH, sets)

    val bypassS2    = s2_willIncSpec && (s2_incWay === selWay) && (s2_incSet === selSet)
    val effSpecIter = Mux(bypassS2, s2_nextSpecIter, entry.specIter)
    val isExitIter  = (effSpecIter + 1.U) === entry.pastIter && entry.pastIter =/= 0.U
    val predTaken   = Mux(isExitIter, !entry.dir, entry.dir)

    s1_hitVec(i)  := hit
    s1_ovrVec(i)  := hit && entry.specValid && (entry.conf >= armConf) && (entry.pastIter >= minTrip)
    s1_predVec(i) := predTaken
    s1_wayVec(i)  := selWay
    s1_setVec(i)  := selSet
  }

  private val s2_hitVec  = RegEnable(s1_hitVec, s1_fire)
  private val s2_ovrVec  = RegEnable(s1_ovrVec, s1_fire)
  private val s2_predVec = RegEnable(s1_predVec, s1_fire)
  private val s2_wayVec  = RegEnable(s1_wayVec, s1_fire)
  private val s2_setVec  = RegEnable(s1_setVec, s1_fire)

  for (i <- 0 until NumBtbResultEntries) {
    val isCond = io.s2_mbtbRes(i).valid && io.s2_mbtbRes(i).bits.attribute.isConditional
    // Keep io.loopValidVec free of late redirect/s2_flush so BPU S2 s2_takenMask has zero flush path;
    // S2/S3 pipeline valid/flush already gates prediction consumption and s2_hasLoopHit gates specIter updates.
    io.loopValidVec(i) := io.enable && isCond && s2_ovrVec(i)
    io.loopTakenVec(i) := s2_predVec(i)
  }

  io.meta.hitVec      := RegEnable(s2_hitVec, s2_fire)
  io.meta.overrideVec := RegEnable(io.loopValidVec, s2_fire)
  io.meta.predVec     := RegEnable(s2_predVec, s2_fire)
  io.meta.wayVec      := RegEnable(s2_wayVec, s2_fire)

  // Advance & phase-lock speculative iteration counter purely in S2 (zero T0-to-S2 commit skew).
  // Ignore any loop branch located after an earlier taken branch/jump in the same fetch block.
  private val s2_condHitMask = VecInit((0 until NumBtbResultEntries).map { i =>
    io.s2_mbtbRes(i).valid && io.s2_mbtbRes(i).bits.attribute.isConditional && s2_hitVec(i)
  })
  private val s2_selOH = PriorityEncoderOH(s2_condHitMask)
  private val s2_selPos = Mux1H(s2_selOH, io.s2_mbtbRes.map(_.bits.cfiPosition))
  private val s2_earlierTaken = VecInit((0 until NumBtbResultEntries).map { j =>
    io.s2_mbtbRes(j).valid && io.s2_nonLoopTaken(j) && (io.s2_mbtbRes(j).bits.cfiPosition < s2_selPos)
  }).asUInt.orR

  private val s2_hasLoopHit    = s2_fire && !io.redirectValid && !io.s2_flush && s2_condHitMask.asUInt.orR && !s2_earlierTaken
  private val s2_selWay        = Mux1H(s2_selOH, s2_wayVec)
  private val s2_selSet        = Mux1H(s2_selOH, s2_setVec)
  private val s2_selEntry      = table(s2_selWay)(s2_selSet)
  private val s2_rawNext       = s2_selEntry.specIter + 1.U
  private val s2_obsDir        = Mux1H(s2_selOH, io.s2_nonLoopTaken)
  private val s2_obsContinuing = s2_obsDir === s2_selEntry.dir

  private val s2_lockedNext = Mux(s2_rawNext >= s2_selEntry.pastIter, 0.U, s2_rawNext)
  private val s2_syncNext = Mux(
    s2_obsContinuing,
    Mux(s2_rawNext >= s2_selEntry.pastIter, s2_selEntry.pastIter, s2_rawNext),
    0.U
  )
  private val s2_lockNow = !s2_selEntry.specValid && !s2_obsContinuing &&
    (s2_selEntry.conf >= armConf) && (s2_selEntry.pastIter >= minTrip) && (s2_rawNext === s2_selEntry.pastIter)

  s2_willIncSpec  := s2_hasLoopHit && (s2_selEntry.pastIter >= minTrip)
  s2_incWay       := s2_selWay
  s2_incSet       := s2_selSet
  s2_nextSpecIter := Mux(s2_selEntry.specValid, s2_lockedNext, s2_syncNext)

  // Track S2->S3 speculative increment so an S3 override cleanly invalidates a mis-incremented entry
  private val s3_incValid = RegNext(s2_willIncSpec, false.B)
  private val s3_incWay   = RegEnable(s2_incWay, s2_willIncSpec)
  private val s3_incSet   = RegEnable(s2_incSet, s2_willIncSpec)

  when(s2_willIncSpec) {
    table(s2_selWay)(s2_selSet).specIter := s2_nextSpecIter
    when(s2_lockNow) {
      table(s2_selWay)(s2_selSet).specValid := true.B
    }
  }

  /* --------------------------------------------------------------------------------------------------------------
     Train Stage T0 (Update architectural trip count, confidence, and replacement age on resolved conditional branches)
     -------------------------------------------------------------------------------------------------------------- */
  private val t0_fire     = io.stageCtrl.t0_fire && io.enable
  private val t0_branches = io.train.branches
  private val t0_condMask = VecInit(t0_branches.map(b => b.valid && b.bits.attribute.isConditional))
  private val t0_backCondMask = VecInit(t0_branches.map { b =>
    val cfiPc = getCfiPcFromPosition(io.train.startPc, b.bits.cfiPosition).toUInt
    b.valid && b.bits.attribute.isConditional && (b.bits.target.toUInt < cfiPc)
  })

  // Prioritize backward loop-back conditional branch in the resolved block over leading guard branches
  private val t0_hasCond     = t0_condMask.asUInt.orR
  private val t0_hasBackCond = t0_backCondMask.asUInt.orR
  private val t0_selOH       = Mux(t0_hasBackCond, PriorityEncoderOH(t0_backCondMask.asUInt), PriorityEncoderOH(t0_condMask.asUInt))
  private val t0_br      = Mux1H(t0_selOH, t0_branches)
  private val t0_cfiPc   = getCfiPcFromPosition(io.train.startPc, t0_br.bits.cfiPosition).toUInt
  private val t0_tag     = loopTag(t0_cfiPc)
  private val t0_setVec  = VecInit((0 until LoopWays).map(w => skewSetIdx(t0_cfiPc, w)))

  private val t0_wayEntries = VecInit((0 until LoopWays).map(w => table(w)(t0_setVec(w))))
  private val t0_wayHits    = VecInit((0 until LoopWays).map(w => t0_wayEntries(w).valid && t0_wayEntries(w).tag === t0_tag))
  private val t0_hit        = t0_wayHits.asUInt.orR
  private val t0_hitWayOH   = PriorityEncoderOH(t0_wayHits)
  private val t0_hitWay     = OHToUInt(t0_hitWayOH)
  private val t0_entry      = Mux1H(t0_hitWayOH, t0_wayEntries)

  // Backward taken conditional branches are prime loop candidates
  private val t0_isBackward = t0_br.bits.target.toUInt < t0_cfiPc

  private val t0_loopUsed    = io.train.meta.loop.overrideVec.asUInt.orR
  private val t0_loopMispred = t0_br.bits.mispredict && t0_loopUsed

  when(t0_fire && t0_hasCond) {
    val actualTaken = t0_br.bits.taken
    when(t0_hit) {
      val setIdx     = t0_setVec(t0_hitWay)
      val nextIter   = t0_entry.currIter + 1.U
      val continuing = actualTaken === t0_entry.dir

      when(t0_loopMispred) {
        // Self-suppress immediately whenever SemantageLoop itself caused a misprediction
        table(t0_hitWay)(setIdx).currIter  := Mux(continuing, nextIter, 0.U)
        table(t0_hitWay)(setIdx).pastIter  := 0.U
        table(t0_hitWay)(setIdx).conf      := 0.U
        table(t0_hitWay)(setIdx).specIter  := 0.U
        table(t0_hitWay)(setIdx).specValid := false.B
        table(t0_hitWay)(setIdx).age       := Mux(t0_entry.age > 0.U, t0_entry.age - 1.U, 0.U)
      }.elsewhen(continuing) {
        // Update architectural currIter only; preserve concurrent S2 specIter/specValid unless trip exceeded
        table(t0_hitWay)(setIdx).currIter := nextIter
        when(t0_entry.pastIter =/= 0.U && nextIter >= t0_entry.pastIter) {
          table(t0_hitWay)(setIdx).pastIter  := 0.U
          table(t0_hitWay)(setIdx).conf      := 0.U
          table(t0_hitWay)(setIdx).specIter  := 0.U
          table(t0_hitWay)(setIdx).specValid := false.B
        }
      }.otherwise {
        // Loop exited! Never arm specValid from commit-stage T0 (phase-locking is performed strictly in S2).
        table(t0_hitWay)(setIdx).currIter := 0.U
        when(t0_entry.pastIter === 0.U) {
          // First observed loop exit: record trip count
          table(t0_hitWay)(setIdx).pastIter  := nextIter
          table(t0_hitWay)(setIdx).conf      := Mux(nextIter > 1.U, 3.U, 0.U)
          table(t0_hitWay)(setIdx).age       := maxAge
          table(t0_hitWay)(setIdx).specIter  := 0.U
          table(t0_hitWay)(setIdx).specValid := false.B
        }.elsewhen(nextIter === t0_entry.pastIter) {
          // Exact trip count match -> boost confidence toward 4'hF; S2 will lock specValid at the exact exit boundary
          val nextConf = Mux(t0_entry.conf >= (maxConf - 3.U), maxConf, t0_entry.conf + 3.U)
          table(t0_hitWay)(setIdx).conf := nextConf
          table(t0_hitWay)(setIdx).age  := maxAge
        }.otherwise {
          // Irregular trip count -> decay/re-learn
          table(t0_hitWay)(setIdx).pastIter  := nextIter
          table(t0_hitWay)(setIdx).conf      := 0.U
          table(t0_hitWay)(setIdx).age       := Mux(t0_entry.age > 0.U, t0_entry.age - 1.U, 0.U)
          table(t0_hitWay)(setIdx).specIter  := 0.U
          table(t0_hitWay)(setIdx).specValid := false.B
        }
      }
    }.elsewhen(t0_br.bits.mispredict || (t0_isBackward && actualTaken)) {
      // Allocate on misprediction or backward loop-back branch in an invalid or zero-age way
      val canAllocMask = VecInit((0 until LoopWays).map { w =>
        !t0_wayEntries(w).valid || t0_wayEntries(w).age === 0.U
      })
      when(canAllocMask.asUInt.orR) {
        val allocWay             = PriorityEncoder(canAllocMask)
        val setIdx               = t0_setVec(allocWay)
        val initDir              = Mux(t0_br.bits.mispredict, !actualTaken, actualTaken)
        val newEntry             = Wire(new SemantageLoopEntry(LoopTagWidth, LoopIterWidth, LoopConfWidth, LoopAgeWidth))
        newEntry.valid           := true.B
        newEntry.specValid       := false.B
        newEntry.tag             := t0_tag
        newEntry.pastIter        := 0.U
        newEntry.currIter        := Mux(actualTaken === initDir, 1.U, 0.U)
        newEntry.specIter        := 0.U
        newEntry.conf            := 0.U
        newEntry.age             := 4.U
        newEntry.dir             := initDir
        table(allocWay)(setIdx)  := newEntry
      }.otherwise {
        // Age decay all 4 skewed candidates so stale entries become replaceable
        for (w <- 0 until LoopWays) {
          val s = t0_setVec(w)
          when(table(w)(s).age > 0.U) {
            table(w)(s).age := table(w)(s).age - 1.U
          }
        }
      }
    }
  }

  // S3 override invalidation: undo stale S2 speculative increment if S3 overrode the block
  when(io.s3_override && s3_incValid) {
    table(s3_incWay)(s3_incSet).specValid := false.B
    table(s3_incWay)(s3_incSet).specIter  := 0.U
  }

  // Full redirect invalidation: clear speculative phase (including wrapped specIter == 0) while preserving learned conf/pastIter
  when(io.redirectValid) {
    for (w <- 0 until LoopWays; s <- 0 until LoopSets) {
      table(w)(s).specValid := false.B
      table(w)(s).specIter  := 0.U
    }
  }

  XSPerfAccumulate("semantage_loop_s2_override", s2_fire && !io.redirectValid && !io.s2_flush && io.loopValidVec.asUInt.orR)
  XSPerfAccumulate("semantage_loop_train_hit", t0_fire && t0_hasCond && t0_hit)
}
