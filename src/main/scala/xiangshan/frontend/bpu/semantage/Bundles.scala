// Copyright (c) 2025-2026 Wangjie & XiangShan Integration
// Licensed under Mulan PSL v2.

package xiangshan.frontend.bpu.semantage

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import xiangshan.frontend.GuardedPc
import xiangshan.frontend.Pc
import xiangshan.frontend.bpu.BpuBundle
import xiangshan.frontend.bpu.BranchAttribute
import xiangshan.frontend.ftq.FtqPtr
import xiangshan.frontend.icache.PrefetchSource

/**
 * Path B Zero-Backend-Forwarding Predecode/Expanded Instruction Lane from IFU Stage 2 -> BPU SPE.
 */
class SemantageIfuInstLane(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val valid:       Bool            = Bool()
  val pc:          Pc              = Pc()
  val instr:       UInt            = UInt(32.W)
  val ftqPtr:      FtqPtr          = new FtqPtr
  val isLastInFtq: Bool            = Bool()
  val attribute:   BranchAttribute = new BranchAttribute
  val predTaken:   Bool            = Bool()
}

/**
 * Rev 4.0 TC-512 Hot-Path Closed-Loop 66-bit SPE Semantic Summary Sideband ({sltRdMask[31:0], loadRdMask[31:0], call, ret}).
 */
class SemantageTcSpeSummary(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val valid:      Bool = Bool()
  val blockStart: Pc   = Pc()
  val sltRdMask:  UInt = UInt(32.W)
  val loadRdMask: UInt = UInt(32.W)
  val callValid:  Bool = Bool()
  val retValid:   Bool = Bool()

  def asPacked66: UInt = Cat(sltRdMask, loadRdMask, callValid, retValid)
}

class IfuToBpuSpeIO(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val fire:       Bool                      = Bool()
  val tcHit:      Bool                      = Bool()
  val tcSpe:      SemantageTcSpeSummary     = new SemantageTcSpeSummary
  val blockStart: Vec[Pc]                   = Vec(FetchPorts, Pc())
  val blockValid: Vec[Bool]                 = Vec(FetchPorts, Bool())
  val lanes:      Vec[SemantageIfuInstLane] = Vec(IBufferEnqueueWidth, new SemantageIfuInstLane)
}

/**
 * Rev 4.0 TC-512 Hit/Miss & L1I Prefetch Grant Feedback from IFU -> FTQ Mode C Shadow Prefetcher & PrefetchQueue.
 */
class IfuToFtqTcFeedbackIO(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val respValid:         Bool = Bool()
  val hit:               Bool = Bool()
  val grantPf:           Bool = Bool()
  val tcFastConsume:     Bool = Bool()
  val tcFastConsumeTwo:  Bool = Bool()
  val macroRejectValid:  Bool = Bool()
  val macroRejectFtqIdx: UInt = UInt(log2Ceil(FtqSize).W)
}

/**
 * Rev 4.0 IFU Predecode False-Hit / Bad-Target / Missed-JAL 1-Cycle FTB Auto-Repair Bundle.
 */
class SemantagePredecRepair(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val valid:       Bool            = Bool()
  val cfiPc:       GuardedPc       = GuardedPc()
  val target:      GuardedPc       = GuardedPc()
  val taken:       Bool            = Bool()
  val attribute:   BranchAttribute = new BranchAttribute
  val isFalseHit:  Bool            = Bool()
}

/**
 * Rev 4.0 3.500 KiB S1 Mini-TAGE 28-bit Packed Entry & Checkpoint/Training Metadata.
 */
class SemantageMtageEntry(tagBits: Int, numSlots: Int, ctrWidth: Int) extends Bundle {
  val tag: UInt      = UInt(tagBits.W)
  val ctr: Vec[UInt] = Vec(numSlots, UInt(ctrWidth.W))
  val u:   Bool      = Bool()
}

class SemantageMtageRedirectMeta(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val ghrPre:      UInt = UInt(MtageGhrT2Len.W)
  val slotMask:    UInt = UInt(MtageSlots.W)
  val predDir:     UInt = UInt(MtageSlots.W)
  val startPcBit5: Bool = Bool()
}

class SemantageMtageResolveMeta(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val idxT1:    UInt                = UInt(MtageIdxBits.W)
  val idxT2:    UInt                = UInt(MtageIdxBits.W)
  val tagT1:    UInt                = UInt(MtageTagBits.W)
  val tagT2:    UInt                = UInt(MtageTagBits.W)
  val hitT1:    Bool                = Bool()
  val hitT2:    Bool                = Bool()
  val wayT1:    Bool                = Bool()
  val wayT2:    Bool                = Bool()
  val provider: UInt                = UInt(2.W) // 0: Base, 1: T1, 2: T2
  val baseDir:  UInt                = UInt(MtageSlots.W)
  val predDir:  UInt                = UInt(MtageSlots.W)
  val entryT1:  SemantageMtageEntry = new SemantageMtageEntry(MtageTagBits, MtageSlots, MtageCtrWidth)
  val entryT2:  SemantageMtageEntry = new SemantageMtageEntry(MtageTagBits, MtageSlots, MtageCtrWidth)
}

/**
 * Speculative recovery snapshot for SPE v2 (NOS RAS+CRCU v2 call-stack fingerprint, IFFU target flow, PPU return taint & SLT mask).
 */
class SemantageSpeRedirectMeta(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val callHist:     UInt = UInt(CallHistLength.W)
  val callFp0:      UInt = UInt(CallFpWidth.W)
  val callFp1:      UInt = UInt(CallFpWidth.W)
  val callFp2:      UInt = UInt(CallFpWidth.W)
  val nosPtr:       UInt = UInt(log2Ceil(NosSpecDepth).W)
  val indTgtHist:   UInt = UInt(IndTgtHistLength.W)
  val flowGhist:    UInt = UInt(FlowGhistLength.W)
  val rvSltMask:    UInt = UInt(32.W)
  val specLoadMask: UInt = UInt(32.W)
  val specRetMask:  UInt = UInt(32.W)
  val a0Lineage:    UInt = UInt(16.W)
}

/**
 * Phase 4fix14a: Native Semantic-SC Feature Bus from SPE (Zero-Lag BSSC Cross-Block PPU + NOS CRCU + IFFU) -> SC.
 * - s0_crcuFlowFeat (16b) & s0_hasCrcuFlowCtx: ready at S0 (pure FF) for 256-set confidence-gated SC CRCU table.
 * - s1_ppuFeat (16b) & s1_brOpHitMask (8b): ready at S1 (from BrOpCache + speculative BSSC) for 512-set SC PPU table.
 */
class SpeToScIO(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val enable:            Bool = Bool()
  val s0_crcuFlowFeat:   UInt = UInt(16.W)
  val s0_hasCrcuFlowCtx: Bool = Bool()
  val s1_ppuFeat:        UInt = UInt(16.W)
  val s1_brOpHitMask:    UInt = UInt(SpeGehlWays.W)
  val s1_loadDepMask:    UInt = UInt(SpeGehlWays.W)
}

/**
 * Resolve training metadata for SPE GEHL tables.
 */
class SemantageSpeResolveMeta(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val ppuIdx:        Vec[UInt] = Vec(PpuGehlLengths.length, UInt(log2Ceil(SpeGehlSets).W))
  val crcuIdx:       Vec[UInt] = Vec(CrcuGehlLengths.length, UInt(log2Ceil(SpeGehlSets).W))
  val iffuIdx:       Vec[UInt] = Vec(IffuGehlLengths.length, UInt(log2Ceil(SpeGehlSets).W))
  val brOpHitMask:   UInt      = UInt(SpeGehlWays.W)
  val spePredVec:    Vec[Bool] = Vec(NumBtbResultEntries, Bool())
  val speUsedVec:    Vec[Bool] = Vec(NumBtbResultEntries, Bool())
  val speAboveTheta: Vec[Bool] = Vec(NumBtbResultEntries, Bool())
}

/**
 * Resolve training metadata for Trimmed 4-way Skewed-Associative Loop Predictor.
 */
class SemantageLoopMeta(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val hitVec:      Vec[Bool] = Vec(NumBtbResultEntries, Bool())
  val overrideVec: Vec[Bool] = Vec(NumBtbResultEntries, Bool())
  val predVec:     Vec[Bool] = Vec(NumBtbResultEntries, Bool())
  val wayVec:      Vec[UInt] = Vec(NumBtbResultEntries, UInt(log2Ceil(LoopWays).W))
}

/**
 * Anchor and online graph training bundles for Rev 4.0 Mode C Adaptive ITLB-Gated Macro-Twig Shadow Prefetcher.
 */
class SemantageShadowAnchor(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val valid:      Bool      = Bool()
  val isOverride: Bool      = Bool()
  val startPc:    GuardedPc = GuardedPc()
  val target:     GuardedPc = GuardedPc()
  val taken:      Bool      = Bool()
  val dirMask:    UInt      = UInt(4.W)
}

class SemantageShadowTrain(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val valid:     Bool = Bool()
  val startPc:   Pc   = Pc()
  val nextPc:    Pc   = Pc()
  val condCount: UInt = UInt(2.W)
  val dirMask:   UInt = UInt(4.W)
  val exitType:  UInt = UInt(2.W) // 0: Fallthrough, 1: TakenCond, 2: Direct/Call, 3: Indirect/Ret
}

class SemantageShadowPrefetchReq(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val vAddr:  GuardedPc      = GuardedPc()
  val source: PrefetchSource = new PrefetchSource
  val hop:    UInt           = UInt(4.W)
}

/**
 * Lookahead FTQ Intra-Block Multi-Slot Trajectory & Partial Rollback Descriptor (with NOS CRCU v2 Prefix-CALL Replay).
 */
class SemantageFtqSlotTraj(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val condSlotMask:      UInt = UInt(FetchBlockInstNum.W)
  val predDirMask:       UInt = UInt(FetchBlockInstNum.W)
  val callSlotMask:      UInt = UInt(FetchBlockInstNum.W)
  val sealPosition:      UInt = UInt(CfiPositionWidth.W)
  val s3Confirmed:       Bool = Bool()
  val partialRolledBack: Bool = Bool()
}

/**
 * Phase 4 (Scheme A): 3-Taken Macro-Block BTB payload, S1 prediction, commit-stream training, and mispred eviction.
 */
class SemantageMacroEntry(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val numSegs:     UInt      = UInt(2.W) // 2 or 3
  val seg0EndPos:  UInt      = UInt(CfiPositionWidth.W)
  val seg1Pc:      GuardedPc = GuardedPc()
  val seg1EndPos:  UInt      = UInt(CfiPositionWidth.W)
  val seg1IsCond:  Bool      = Bool()
  val seg2Pc:      GuardedPc = GuardedPc()
  val seg2EndPos:  UInt      = UInt(CfiPositionWidth.W)
  val seg2IsCond:  Bool      = Bool()
  val finalTarget: GuardedPc = GuardedPc()
  val macroHash:   UInt      = UInt(8.W)
}

class SemantageMacroPred(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val valid:       Bool      = Bool()
  val numSegs:     UInt      = UInt(2.W) // 2 or 3
  val seg0EndPos:  UInt      = UInt(CfiPositionWidth.W)
  val seg1Pc:      GuardedPc = GuardedPc()
  val seg1EndPos:  UInt      = UInt(CfiPositionWidth.W)
  val seg1IsCond:  Bool      = Bool()
  val seg2Pc:      GuardedPc = GuardedPc()
  val seg2EndPos:  UInt      = UInt(CfiPositionWidth.W)
  val seg2IsCond:  Bool      = Bool()
  val finalTarget: GuardedPc = GuardedPc()
  val macroHash:   UInt      = UInt(8.W)
}

class SemantageMacroTrain(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val valid:       Bool      = Bool()
  val seg0Pc:      GuardedPc = GuardedPc()
  val seg0EndPos:  UInt      = UInt(CfiPositionWidth.W)
  val seg1Pc:      GuardedPc = GuardedPc()
  val seg1EndPos:  UInt      = UInt(CfiPositionWidth.W)
  val seg1IsCond:  Bool      = Bool()
  val seg2Pc:      GuardedPc = GuardedPc()
  val seg2EndPos:  UInt      = UInt(CfiPositionWidth.W)
  val seg2IsCond:  Bool      = Bool()
  val finalTarget: GuardedPc = GuardedPc()
  val numSegs:     UInt      = UInt(2.W) // 2 or 3
}

class SemantageMacroMispred(implicit p: Parameters) extends BpuBundle with HasSemantageParameters {
  val valid:  Bool      = Bool()
  val seg0Pc: GuardedPc = GuardedPc()
}
