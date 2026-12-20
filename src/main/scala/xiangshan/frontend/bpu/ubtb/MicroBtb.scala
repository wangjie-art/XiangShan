// Copyright (c) 2024-2026 Beijing Institute of Open Source Chip (BOSC)
// Copyright (c) 2020-2026 Institute of Computing Technology, Chinese Academy of Sciences
// Copyright (c) 2020-2021 Peng Cheng Laboratory
//
// XiangShan is licensed under Mulan PSL v2.
// You can use this software according to the terms and conditions of the Mulan PSL v2.
// You may obtain a copy of Mulan PSL v2 at:
//          https://license.coscl.org.cn/MulanPSL2
//
// THIS SOFTWARE IS PROVIDED ON AN "AS IS" BASIS, WITHOUT WARRANTIES OF ANY KIND,
// EITHER EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO NON-INFRINGEMENT,
// MERCHANTABILITY OR FIT FOR A PARTICULAR PURPOSE.
//
// See the Mulan PSL v2 for more details.

package xiangshan.frontend.bpu.ubtb

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.XSPerfAccumulate
import xiangshan.frontend.Pc
import xiangshan.frontend.bpu.BasePredictor
import xiangshan.frontend.bpu.BasePredictorIO
import xiangshan.frontend.bpu.BranchAttribute
import xiangshan.frontend.bpu.HasFastTrainIO
import xiangshan.frontend.bpu.Prediction

/**
 * Wangjie Rev 4.0 Enhanced Multi-Exit MicroBtb (uFTB):
 * - Dual-Exit Slot1 + Slot2 support
 * - Parallel S1 Mini-TAGE 6-Slot Dynamic Direction Override input (`s1MtageHit`, `s1MtageDir`)
 * - Exports `s1BaseSlotMask` and `s1BaseDirMask` to `SemantageS1MiniTage` (zero extra Base SRAM!)
 * - 1-Cycle IFU Predecode False-Hit Immediate Auto-Repair (`predecFalseHitValid`, `predecFalseHitPc`)
 */
class MicroBtb(implicit p: Parameters) extends BasePredictor with HasMicroBtbParameters with Helpers {
  private val numMtageSlots = bpuParameters.semantageParameters.MtageSlots

  class MicroBtbIO(implicit p: Parameters) extends BasePredictorIO with HasFastTrainIO {
    val s1MtageHit:     Bool              = Input(Bool())
    val s1MtageConf:    UInt              = Input(UInt(numMtageSlots.W))
    val s1MtageDir:     UInt              = Input(UInt(numMtageSlots.W))
    val predecFalseHit: Valid[Pc]         = Input(Valid(Pc()))

    val s1BaseSlotMask: UInt              = Output(UInt(numMtageSlots.W))
    val s1BaseDirMask:  UInt              = Output(UInt(numMtageSlots.W))
    val prediction:     Valid[Prediction] = Output(Valid(new Prediction))
  }

  val io: MicroBtbIO = IO(new MicroBtbIO)

  println(f"MicroBtb:")
  println(f"  Size(full-assoc): $NumEntries")
  println(f"  Replacer: $Replacer")
  println(f"  Address fields:")
  addrFields.show(indent = 4)

  io.sramResetDone := true.B
  io.trainReady    := true.B

  private def posToSlot6(pos: UInt): UInt = {
    val padded = pos.pad(CfiPositionWidth)
    val q      = padded(CfiPositionWidth - 1, (CfiPositionWidth - 3).max(0))
    Mux(q >= (numMtageSlots - 1).U, (numMtageSlots - 1).U(3.W), q.pad(3))
  }

  /* *** submodules *** */
  private val entries = RegInit(VecInit(Seq.fill(NumEntries)(0.U.asTypeOf(new MicroBtbEntry))))

  private val replacer = Module(new MicroBtbReplacer)
  replacer.io.usefulCnt := VecInit(entries.map(_.usefulCnt))

  /* *** predict stage 0 *** */
  private val s0_fire = io.stageCtrl.s0_fire && io.enable

  private val t1_fire     = Wire(Bool())
  private val t1_allocate = Wire(Bool())

  private val s0_startPc = io.startPc
  private val s0_tag     = getTag(s0_startPc)

  private val s0_hitOH = VecInit(entries.map(e => e.valid && e.tag === s0_tag)).asUInt
  assert(!s0_fire || PopCount(s0_hitOH) <= 1.U, "MicroBtb hitOH should be one-hot")

  private val s0_hitIdx      = OHToUInt(s0_hitOH)
  private val s0_hitT1Victim = t1_fire && t1_allocate && replacer.io.victim === s0_hitIdx

  /* *** predict stage 1 *** */
  private val s1_fire        = io.stageCtrl.s1_fire && io.enable
  private val s1_startPc     = RegEnable(s0_startPc, s0_fire)
  private val s1_hitOH       = RegEnable(s0_hitOH, s0_fire)
  private val s1_hitT1Victim = RegEnable(s0_hitT1Victim, s0_fire)

  private val s1_hit = s1_hitOH.orR && !s1_hitT1Victim
  XSPerfAccumulate("false_hit", s1_hitOH.orR && s1_hitT1Victim)

  private val s1_hitIdx   = OHToUInt(s1_hitOH)
  private val s1_hitEntry = Mux1H(s1_hitOH, entries)

  private val enableMultiExit = bpuParameters.semantageParameters.EnableMultiExitUftb
  private val s1_slot1IsCond  = s1_hitEntry.slot1.attribute.isConditional
  private val s1_slot2IsCond  = s1_hitEntry.slot2.valid && s1_hitEntry.slot2.attribute.isConditional
  private val s1_slot1Idx6    = posToSlot6(s1_hitEntry.slot1.position)
  private val s1_slot2Idx6    = posToSlot6(s1_hitEntry.slot2.position)

  // Phase 4fix7: Only gate slot1 with dirCtr when slot2 is valid; single-exit entries match baseline stability
  private val s1_baseSlot1Taken = !enableMultiExit.B || !s1_hitEntry.slot2.valid || s1_hitEntry.slot1.dirCtr(1)
  private val s1_baseSlot2Taken = s1_hitEntry.slot2.taken

  // Export 6-slot base direction & slot mask to SemantageS1MiniTage
  private val baseMaskW = WireInit(VecInit.fill(numMtageSlots)(false.B))
  private val baseDirW  = WireInit(VecInit.fill(numMtageSlots)(false.B))
  when(s1_hit) {
    when(s1_slot1IsCond) {
      baseMaskW(s1_slot1Idx6) := true.B
      baseDirW(s1_slot1Idx6)  := s1_baseSlot1Taken
    }
    when(enableMultiExit.B && s1_slot2IsCond) {
      baseMaskW(s1_slot2Idx6) := true.B
      baseDirW(s1_slot2Idx6)  := s1_baseSlot2Taken
    }
  }
  io.s1BaseSlotMask := baseMaskW.asUInt
  io.s1BaseDirMask  := baseDirW.asUInt

  // Combine uFTB base direction with parallel S1 Mini-TAGE dynamic override (confidence-gated per slot)
  private val s1_slot1CondTaken = Mux(io.s1MtageHit && io.s1MtageConf(s1_slot1Idx6), io.s1MtageDir(s1_slot1Idx6), s1_baseSlot1Taken)
  private val s1_slot2CondTaken = Mux(io.s1MtageHit && io.s1MtageConf(s1_slot2Idx6), io.s1MtageDir(s1_slot2Idx6), s1_baseSlot2Taken)

  private val s1_slot1Taken = !s1_slot1IsCond || s1_slot1CondTaken
  private val s1_slot2Taken = s1_hitEntry.slot2.valid && Mux(s1_hitEntry.slot2.attribute.isConditional, s1_slot2CondTaken, s1_hitEntry.slot2.taken)
  private val s1_useSlot2   = enableMultiExit.B && !s1_slot1Taken && s1_slot2Taken
  private val s1_anyTaken   = s1_slot1Taken || s1_useSlot2

  io.prediction.valid            := s1_hit && io.enable
  io.prediction.bits.taken       := s1_hit && s1_anyTaken
  io.prediction.bits.cfiPosition := Mux(s1_useSlot2, s1_hitEntry.slot2.position, s1_hitEntry.slot1.position)
  io.prediction.bits.target := Mux(
    s1_useSlot2,
    getFullTarget(s1_startPc, s1_hitEntry.slot2.target, s1_hitEntry.slot2.targetCarry),
    getFullTarget(s1_startPc, s1_hitEntry.slot1.target, s1_hitEntry.slot1.targetCarry)
  )
  io.prediction.bits.attribute := Mux(s1_useSlot2, s1_hitEntry.slot2.attribute, s1_hitEntry.slot1.attribute)

  XSPerfAccumulate("semantage_uftb_use_slot2", s1_hit && s1_fire && s1_useSlot2)
  XSPerfAccumulate("semantage_uftb_mtage_dir_override", s1_hit && s1_fire && io.s1MtageHit && s1_slot1IsCond && (s1_slot1CondTaken =/= s1_baseSlot1Taken))

  replacer.io.predTouch.valid := s1_hit && s1_fire
  replacer.io.predTouch.bits  := s1_hitIdx

  /* *** train stage 0 *** */
  private val t0_useFast    = io.fastTrain.get.valid
  private val t0_useResolve = io.stageCtrl.t0_fire && io.train.mispredictBranch.valid

  private val t0_fire    = (t0_useFast || t0_useResolve) && io.enable
  private val t0_startPc = Mux(t0_useResolve, io.train.startPc, io.fastTrain.get.bits.startPc)
  private val t0_branch  = Mux(t0_useResolve, io.train.mispredictBranch.bits, io.fastTrain.get.bits.branch)

  private val t0_actualTaken = t0_branch.taken
  private val t0_position    = t0_branch.cfiPosition
  private val t0_fullTarget  = t0_branch.target
  private val t0_attribute   = t0_branch.attribute

  private val t0_tag         = getTag(t0_startPc)
  private val t0_target      = getEntryTarget(t0_fullTarget)
  private val t0_targetCarry = if (EnableTargetFix) Option(getTargetCarry(t0_startPc, t0_fullTarget)) else None

  /* *** train stage 1 *** */
  t1_fire := RegNext(t0_fire, false.B)
  private val t1_tag         = RegEnable(t0_tag, t0_fire)
  private val t1_actualTaken = RegEnable(t0_actualTaken, t0_fire)
  private val t1_position    = RegEnable(t0_position, t0_fire)
  private val t1_target      = RegEnable(t0_target, t0_fire)
  private val t1_attribute   = RegEnable(t0_attribute, t0_fire)
  private val t1_targetCarry = t0_targetCarry.map(w => RegEnable(w, t0_fire))

  private val t1_hitOH    = VecInit(entries.map(e => e.valid && e.tag === t1_tag)).asUInt
  private val t1_hit      = t1_hitOH.orR
  private val t1_hitIdx   = OHToUInt(t1_hitOH)
  private val t1_hitEntry = Mux1H(t1_hitOH, entries)

  private val t1_updatedEntry = WireDefault(t1_hitEntry)

  private val t1_hitNotUseful     = t1_hitEntry.usefulCnt.isSaturateNegative
  private val t1_hitPositionSame  = t1_hitEntry.slot1.position === t1_position
  private val t1_hitAttributeSame = t1_hitEntry.slot1.attribute === t1_attribute
  private val t1_hitTargetSame    = t1_hitEntry.slot1.target === t1_target

  private val t1_hitSlot2Same = t1_hitEntry.slot2.valid &&
    t1_hitEntry.slot2.position === t1_position &&
    t1_hitEntry.slot2.attribute === t1_attribute &&
    t1_hitEntry.slot2.target === t1_target

  private def initEntryIfNotUseful(notUseful: Bool): Unit =
    when(notUseful) {
      t1_updatedEntry.tag := t1_tag
      t1_updatedEntry.usefulCnt.resetSaturatePositive()
      t1_updatedEntry.slot1.position       := t1_position
      t1_updatedEntry.slot1.attribute      := t1_attribute
      t1_updatedEntry.slot1.target         := t1_target
      t1_updatedEntry.slot1.isStaticTarget := true.B
      t1_updatedEntry.slot1.dirCtr         := 3.U
      t1_updatedEntry.slot1.targetCarry.foreach(_ := t1_targetCarry.get)
      t1_updatedEntry.slot2.valid := false.B
      t1_updatedEntry.slot2.taken := false.B
    }.otherwise {
      t1_updatedEntry.usefulCnt := t1_hitEntry.usefulCnt.getDecrease()
    }

  when(t1_fire) {
    when(!t1_hit) {
      initEntryIfNotUseful(true.B)
    }.elsewhen(t1_hitAttributeSame && t1_hitPositionSame && t1_hitTargetSame) {
      when(t1_actualTaken) {
        t1_updatedEntry.usefulCnt := t1_hitEntry.usefulCnt.getIncrease()
        t1_updatedEntry.slot1.dirCtr := Mux(
          t1_hitEntry.slot1.dirCtr === 3.U,
          3.U,
          t1_hitEntry.slot1.dirCtr + 1.U
        )
      }.otherwise {
        t1_updatedEntry.slot1.dirCtr := Mux(
          t1_hitEntry.slot1.dirCtr === 0.U,
          0.U,
          t1_hitEntry.slot1.dirCtr - 1.U
        )
        when(!(enableMultiExit.B && t1_hitEntry.slot2.valid)) {
          initEntryIfNotUseful(t1_hitNotUseful)
        }
      }
    }.elsewhen(enableMultiExit.B && t1_actualTaken && t1_position > t1_hitEntry.slot1.position && t1_hitEntry.slot1.attribute.isConditional) {
      t1_updatedEntry.slot1.dirCtr    := Mux(t1_hitEntry.slot1.dirCtr === 0.U, 0.U, t1_hitEntry.slot1.dirCtr - 1.U)
      t1_updatedEntry.slot2.valid     := true.B
      t1_updatedEntry.slot2.taken     := true.B
      t1_updatedEntry.slot2.position  := t1_position
      t1_updatedEntry.slot2.attribute := t1_attribute
      t1_updatedEntry.slot2.target    := t1_target
      t1_updatedEntry.slot2.targetCarry.foreach(_ := t1_targetCarry.get)
      t1_updatedEntry.usefulCnt := t1_hitEntry.usefulCnt.getIncrease()
    }.elsewhen(enableMultiExit.B && t1_actualTaken && t1_position < t1_hitEntry.slot1.position && t1_attribute.isConditional) {
      t1_updatedEntry.slot2.valid     := true.B
      t1_updatedEntry.slot2.taken     := true.B
      t1_updatedEntry.slot2.position  := t1_hitEntry.slot1.position
      t1_updatedEntry.slot2.attribute := t1_hitEntry.slot1.attribute
      t1_updatedEntry.slot2.target    := t1_hitEntry.slot1.target
      t1_updatedEntry.slot2.targetCarry.zip(t1_hitEntry.slot1.targetCarry).foreach { case (d, s) => d := s }
      t1_updatedEntry.slot1.position       := t1_position
      t1_updatedEntry.slot1.attribute      := t1_attribute
      t1_updatedEntry.slot1.target         := t1_target
      t1_updatedEntry.slot1.isStaticTarget := true.B
      t1_updatedEntry.slot1.dirCtr         := 3.U
      t1_updatedEntry.slot1.targetCarry.foreach(_ := t1_targetCarry.get)
      t1_updatedEntry.usefulCnt := t1_hitEntry.usefulCnt.getIncrease()
    }.elsewhen(enableMultiExit.B && t1_hitSlot2Same) {
      t1_updatedEntry.slot2.taken := t1_actualTaken
      when(t1_actualTaken) {
        t1_updatedEntry.usefulCnt := t1_hitEntry.usefulCnt.getIncrease()
      }
    }.otherwise {
      initEntryIfNotUseful(t1_hitNotUseful)
      when(!t1_hitTargetSame) {
        t1_updatedEntry.slot1.isStaticTarget := false.B
      }
    }
  }

  t1_allocate := !t1_hit && t1_actualTaken
  private val t1_updateIdx = Mux(t1_hit, t1_hitIdx, replacer.io.victim)
  when(t1_fire && (t1_hit || t1_allocate)) {
    entries(t1_updateIdx) := t1_updatedEntry
  }

  // Rev 4.0 1-Cycle IFU Predecode False-Hit Immediate Auto-Repair (rvi_predec_fb.sv):
  // Immediately invalidate bogus MicroBtb entry on IFU predecode false-hit so it never re-flushes S1!
  private val enableAutoRepair = bpuParameters.semantageParameters.EnablePredecAutoRepair
  private val repairTag        = getTag(io.predecFalseHit.bits)
  private val repairHitOH      = VecInit(entries.map(e => e.valid && e.tag === repairTag)).asUInt
  when(enableAutoRepair.B && io.enable && io.predecFalseHit.valid && repairHitOH.orR) {
    for (idx <- 0 until NumEntries) {
      when(repairHitOH(idx)) {
        entries(idx).usefulCnt.resetSaturateNegative()
        entries(idx).slot2.valid := false.B
        entries(idx).slot2.taken := false.B
      }
    }
  }
  XSPerfAccumulate("semantage_predec_uftb_auto_repair", enableAutoRepair.B && io.enable && io.predecFalseHit.valid && repairHitOH.orR)

  replacer.io.trainTouch.valid := t1_fire
  replacer.io.trainTouch.bits  := t1_updateIdx

  /* *** perf *** */
  XSPerfAccumulate("predHit", s1_hit && s1_fire)
  XSPerfAccumulate("predMiss", !s1_hit && s1_fire)

  XSPerfAccumulate("s1Hits3FallThrough", t1_fire && t1_hit && !t1_actualTaken)
  XSPerfAccumulate("s1Misses3Taken", t1_fire && !t1_hit && t1_actualTaken)
  XSPerfAccumulate("s1Hits3Taken", t1_fire && t1_hit && t1_actualTaken)
  XSPerfAccumulate("s1Misses3FallThrough", t1_fire && !t1_hit && !t1_actualTaken)

  XSPerfAccumulate("s1InvalidatedEntries", t1_fire && t1_hit && !t1_actualTaken && t1_hitNotUseful)
  XSPerfAccumulate("trainHitEntries", t1_fire && t1_hit)

  XSPerfAccumulate("allocateNotUseful", t1_fire && t1_allocate && replacer.io.perf.replaceNotUseful)
  XSPerfAccumulate("allocatePlru", t1_fire && t1_allocate && !replacer.io.perf.replaceNotUseful)
  XSPerfAccumulate(
    "replace",
    t1_fire && t1_hit && (
      !t1_hitAttributeSame && t1_hitNotUseful ||
        t1_hitAttributeSame && !t1_hitPositionSame && t1_hitNotUseful
    )
  )
}
