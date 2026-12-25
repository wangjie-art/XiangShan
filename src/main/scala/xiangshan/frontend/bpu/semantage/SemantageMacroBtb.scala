// Copyright (c) 2025-2026 Wangjie & XiangShan Integration
// Licensed under Mulan PSL v2.

package xiangshan.frontend.bpu.semantage

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.XSPerfAccumulate
import utility.sram.SRAMTemplate
import xiangshan.frontend.GuardedPc
import xiangshan.frontend.bpu.BpuModule
import xiangshan.frontend.bpu.StageCtrl

/**
 * Phase 4 (Scheme A): 3-Taken Macro-Block BTB (64 sets x 2 ways = 128 entries, 1R1W SRAM + FF tag/conf shadow).
 *
 * Predicts 2-Taken or 3-Taken hot chains in S0->S1 parallel with uFTB/aBTB/MiniTAGE:
 *   - S0: index by startPc; read 2-way 1R1W SRAM payload (`bypassWrite = false` for 3.0 GHz STA).
 *   - S1: parallel FF tag & confidence (>= 2) match outputs `(numSegs, seg0EndPos, seg1Pc, seg1EndPos, seg2Pc, seg2EndPos, finalTarget, macroHash)`.
 *   - Train: fed by FTQ commit-stream chain builder (only RAS-safe, direct/cond, Taken chains that fit the 5-bit ftqOffset partition).
 *   - Mispred: fed by FTQ backend redirect on `numSegs > 1` entries to immediately decay/evict unstable macro chains.
 */
class SemantageMacroBtb(implicit p: Parameters) extends BpuModule with HasSemantageParameters {

  class SemantageMacroBtbIO extends Bundle {
    val enable:    Bool                  = Input(Bool())
    val stageCtrl: StageCtrl             = Input(new StageCtrl)
    val startPc:   GuardedPc             = Input(GuardedPc())
    val train:     SemantageMacroTrain   = Input(new SemantageMacroTrain)
    val mispred:   SemantageMacroMispred = Input(new SemantageMacroMispred)

    val sramResetDone: Bool               = Output(Bool())
    val s1_pred:       SemantageMacroPred = Output(new SemantageMacroPred)
  }

  val io: SemantageMacroBtbIO = IO(new SemantageMacroBtbIO)

  private def calcIdx(pc: GuardedPc): UInt = {
    val raw = pc.unGuard.toUInt
    raw(MacroBtbIdxBits, 1) ^ raw(MacroBtbIdxBits * 2, MacroBtbIdxBits + 1)
  }

  private def calcTag(pc: GuardedPc): UInt = {
    val raw = pc.unGuard.toUInt
    raw(MacroBtbTagBits + MacroBtbIdxBits, MacroBtbIdxBits + 1) ^
      raw(MacroBtbTagBits, 1)
  }

  private def calcMacroHash(seg1Pc: GuardedPc, seg2Pc: GuardedPc, numSegs: UInt): UInt = {
    val p1 = seg1Pc.unGuard.toUInt
    val p2 = seg2Pc.unGuard.toUInt
    val h1 = p1(8, 1) ^ p1(16, 9)
    val h2 = Mux(numSegs === 3.U, p2(8, 1) ^ p2(16, 9), 0.U(8.W))
    val h  = h1 ^ h2 ^ Cat(0.U(6.W), numSegs)
    Mux(h === 0.U, 1.U(8.W), h)
  }

  private def calcChainHash(seg1Pc: GuardedPc, seg2Pc: GuardedPc, finalTarget: GuardedPc, numSegs: UInt): UInt = {
    val p1 = seg1Pc.unGuard.toUInt
    val p2 = seg2Pc.unGuard.toUInt
    val ft = finalTarget.unGuard.toUInt
    val h1 = p1(8, 1) ^ p1(16, 9)
    val h2 = Mux(numSegs === 3.U, p2(8, 1) ^ p2(16, 9), 0.U(8.W))
    val hf = ft(8, 1) ^ ft(16, 9)
    h1 ^ h2 ^ hf ^ Cat(0.U(6.W), numSegs)
  }

  // 1R1W SRAM for Macro-Block payload (64 sets x 2 ways, bypassWrite = false for 3.0 GHz STA)
  private val dataSram = Module(new SRAMTemplate(
    new SemantageMacroEntry,
    set = MacroBtbSets,
    way = MacroBtbWays,
    singlePort = false,
    shouldReset = true,
    holdRead = true,
    bypassWrite = false,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_macro_btb")
  ))

  io.sramResetDone := dataSram.io.resetDone

  // Compact FF shadow directory (128 x 25b = 400 bytes) for 1-cycle zero-port-conflict tag/chain-hash check, conf update & eviction
  private val metaValid     = RegInit(VecInit.fill(MacroBtbSets)(VecInit.fill(MacroBtbWays)(false.B)))
  private val metaBanned    = RegInit(VecInit.fill(MacroBtbSets)(VecInit.fill(MacroBtbWays)(false.B)))
  private val metaTag       = RegInit(VecInit.fill(MacroBtbSets)(VecInit.fill(MacroBtbWays)(0.U(MacroBtbTagBits.W))))
  private val metaChainHash = RegInit(VecInit.fill(MacroBtbSets)(VecInit.fill(MacroBtbWays)(0.U(8.W))))
  private val metaConf      = RegInit(VecInit.fill(MacroBtbSets)(VecInit.fill(MacroBtbWays)(0.U(MacroBtbConfWidth.W))))
  private val setPlru       = RegInit(VecInit.fill(MacroBtbSets)(false.B))

  // Train & Mispred Eviction (mispred has priority over train on the same cycle)
  private val mIdx   = calcIdx(io.mispred.seg0Pc)
  private val mTag   = calcTag(io.mispred.seg0Pc)
  private val mHitW0 = metaValid(mIdx)(0) && (metaTag(mIdx)(0) === mTag)
  private val mHitW1 = metaValid(mIdx)(1) && (metaTag(mIdx)(1) === mTag)

  private val tIdx   = calcIdx(io.train.seg0Pc)
  private val tTag   = calcTag(io.train.seg0Pc)
  private val tHitW0 = metaValid(tIdx)(0) && (metaTag(tIdx)(0) === tTag)
  private val tHitW1 = metaValid(tIdx)(1) && (metaTag(tIdx)(1) === tTag)
  private val tHit   = tHitW0 || tHitW1
  private val tWay   = Mux(
    tHit,
    tHitW1 && !tHitW0,
    Mux(!metaValid(tIdx)(0), false.B, Mux(!metaValid(tIdx)(1), true.B, setPlru(tIdx)))
  )

  private val tHitBanned = tHit && metaBanned(tIdx)(tWay)
  private val doMispred  = io.enable && io.sramResetDone && io.mispred.valid
  private val doTrain    = io.enable && io.sramResetDone && io.train.valid && !doMispred && !tHitBanned && (io.train.numSegs >= 2.U)

  // S0 -> S1 Lookup (guard against bypassWrite = false read-during-write hazard on the same set)
  private val s0_fire       = io.stageCtrl.s0_fire && io.enable && io.sramResetDone
  private val s0_idx        = calcIdx(io.startPc)
  private val s0_tag        = calcTag(io.startPc)
  private val s0_rwConflict = doTrain && (tIdx === s0_idx)

  dataSram.io.r.apply(s0_fire, s0_idx)

  private val s1_valid      = RegEnable(s0_fire, false.B, io.stageCtrl.s0_fire)
  private val s1_idx        = RegEnable(s0_idx, s0_fire)
  private val s1_tag        = RegEnable(s0_tag, s0_fire)
  private val s1_rwConflict = RegEnable(s0_rwConflict, false.B, s0_fire)

  // Phase 5a (Pillar 1): High-confidence threshold (>= 8: 2 commits for direct JAL tails, 8 for stable cond tails) with sticky mispred ban
  private val maxConf  = ((1 << MacroBtbConfWidth) - 1).U(MacroBtbConfWidth.W)
  private val hitConf  = 8.U(MacroBtbConfWidth.W)
  private val s1_hitW0 = s1_valid && !s1_rwConflict && metaValid(s1_idx)(0) && !metaBanned(s1_idx)(0) && (metaTag(s1_idx)(0) === s1_tag) && (metaConf(s1_idx)(0) >= hitConf)
  private val s1_hitW1 = s1_valid && !s1_rwConflict && metaValid(s1_idx)(1) && !metaBanned(s1_idx)(1) && (metaTag(s1_idx)(1) === s1_tag) && (metaConf(s1_idx)(1) >= hitConf)
  private val s1_hit   = s1_hitW0 || s1_hitW1
  private val s1_way   = s1_hitW1 && !s1_hitW0

  private val s1_entry = Mux(s1_way, dataSram.io.r.resp.data(1), dataSram.io.r.resp.data(0))

  io.s1_pred.valid       := s1_hit && (s1_entry.numSegs >= 2.U)
  io.s1_pred.numSegs     := s1_entry.numSegs
  io.s1_pred.seg0EndPos  := s1_entry.seg0EndPos
  io.s1_pred.seg1Pc      := s1_entry.seg1Pc
  io.s1_pred.seg1EndPos  := s1_entry.seg1EndPos
  io.s1_pred.seg1IsCond  := s1_entry.seg1IsCond
  io.s1_pred.seg2Pc      := s1_entry.seg2Pc
  io.s1_pred.seg2EndPos  := s1_entry.seg2EndPos
  io.s1_pred.seg2IsCond  := s1_entry.seg2IsCond
  io.s1_pred.finalTarget := s1_entry.finalTarget
  io.s1_pred.macroHash   := s1_entry.macroHash

  when(io.stageCtrl.s1_fire && s1_hit) {
    setPlru(s1_idx) := !s1_way
  }

  private val wChainHash = calcChainHash(io.train.seg1Pc, io.train.seg2Pc, io.train.finalTarget, io.train.numSegs)
  private val tChainSame = tHit && (metaChainHash(tIdx)(tWay) === wChainHash)

  private val wEntry = Wire(new SemantageMacroEntry)
  wEntry.numSegs     := io.train.numSegs
  wEntry.seg0EndPos  := io.train.seg0EndPos
  wEntry.seg1Pc      := io.train.seg1Pc
  wEntry.seg1EndPos  := io.train.seg1EndPos
  wEntry.seg1IsCond  := io.train.seg1IsCond
  wEntry.seg2Pc      := io.train.seg2Pc
  wEntry.seg2EndPos  := io.train.seg2EndPos
  wEntry.seg2IsCond  := io.train.seg2IsCond
  wEntry.finalTarget := io.train.finalTarget
  wEntry.macroHash   := calcMacroHash(io.train.seg1Pc, io.train.seg2Pc, io.train.numSegs)

  private val tIsPureDirect = !io.train.seg1IsCond && !((io.train.numSegs === 3.U) && io.train.seg2IsCond)
  private val tStep         = Mux(tIsPureDirect, 4.U(MacroBtbConfWidth.W), 1.U(MacroBtbConfWidth.W))
  private val tNextConfSum  = metaConf(tIdx)(tWay) +& tStep
  private val tNextConf     = Mux(tNextConfSum >= maxConf, maxConf, tNextConfSum(MacroBtbConfWidth - 1, 0))

  when(doMispred) {
    when(mHitW0) {
      metaBanned(mIdx)(0) := true.B
      metaConf(mIdx)(0)   := 0.U
    }
    when(mHitW1) {
      metaBanned(mIdx)(1) := true.B
      metaConf(mIdx)(1)   := 0.U
    }
  }.elsewhen(doTrain) {
    metaValid(tIdx)(tWay)     := true.B
    metaBanned(tIdx)(tWay)    := false.B
    metaTag(tIdx)(tWay)       := tTag
    metaChainHash(tIdx)(tWay) := wChainHash
    metaConf(tIdx)(tWay)      := Mux(tChainSame, tNextConf, tStep)
    setPlru(tIdx)             := !tWay
  }

  dataSram.io.w.apply(doTrain, wEntry, tIdx, Mux(tWay, "b10".U(2.W), "b01".U(2.W)))

  XSPerfAccumulate("semantage_macro_btb_s1_hit", io.stageCtrl.s1_fire && io.s1_pred.valid)
  XSPerfAccumulate("semantage_macro_btb_s1_hit_2t", io.stageCtrl.s1_fire && io.s1_pred.valid && io.s1_pred.numSegs === 2.U)
  XSPerfAccumulate("semantage_macro_btb_s1_hit_3t", io.stageCtrl.s1_fire && io.s1_pred.valid && io.s1_pred.numSegs === 3.U)
  XSPerfAccumulate("semantage_macro_btb_train", doTrain)
  XSPerfAccumulate("semantage_macro_btb_mispred_evict", doMispred && (mHitW0 || mHitW1))
}
