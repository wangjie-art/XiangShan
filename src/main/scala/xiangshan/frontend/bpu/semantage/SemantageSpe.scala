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
import xiangshan.frontend.bpu.Prediction
import xiangshan.frontend.bpu.SaturateCounter
import xiangshan.frontend.bpu.StageCtrl
import xiangshan.frontend.bpu.tage.{TakenCounter => TageTakenCounter}

class SemantageBrOpEntry(tagBits: Int) extends Bundle {
  val valid:      Bool = Bool()
  val tag:        UInt = UInt(tagBits.W)
  val rs1:        UInt = UInt(5.W)
  val rs2:        UInt = UInt(5.W)
  val rs2IsZero:  Bool = Bool()
  // Intra-block static producer lineage (eliminates 10..30-cycle decoupled BPU-to-IFU PPU lag)
  val hasIntra1:  Bool = Bool()
  val intraSlt1:  Bool = Bool()
  val intraProd1: UInt = UInt(16.W)
  val hasIntra2:  Bool = Bool()
  val intraSlt2:  Bool = Bool()
  val intraProd2: UInt = UInt(16.W)
}


/**
 * Wangjie Rev 4.0 SEMANTAGE Semantic Provenance Engine v2 (SPE + NOS RAS-32/CRCU v2 + Closed-Loop TC-512 Sideband):
 * - Path B Zero-Backend-Value-Forwarding Provenance Propagation Unit (PPU: 68B register lineage + RV64 SLT mask)
 * - Dual-Source Closed-Loop SPE Feed: Cold-path IFU expanded lanes + Hot-path TC-512 66b Semantic Summary Sideband
 * - Unified NOS RAS-32 + CRCU v2 (Shadow Top-3 call fingerprints, 32e NOS, CALL->RET folding, Partial-Rollback CALL replay)
 * - Indirect Flow Fusion Unit (IFFU: 28b folded indirect jump target history + 28b direction history)
 * - Zero-Bias Symmetric 3x3 Banked GEHL Semantic Tables + 64-entry Exact-FTQ-Indexed Training Snapshot Ring
 */
class SemantageSpe(implicit p: Parameters)
    extends BpuModule
    with HasSemantageParameters
    with HalfAlignHelper {

  class SemantageSpeIO extends Bundle {
    val enable:                 Bool                        = Input(Bool())
    val stageCtrl:              StageCtrl                   = Input(new StageCtrl)
    val startPc:                Pc                          = Input(Pc())
    val s1_startPc:             Pc                          = Input(Pc())
    val s2_startPc:             Pc                          = Input(Pc())
    val s3_startPc:             Pc                          = Input(Pc())
    val s2_ftqIdx:              UInt                        = Input(UInt(log2Ceil(FtqSize).W))
    val s1_prediction:          Prediction                  = Input(new Prediction)
    val s2_override:            Bool                        = Input(Bool())
    val s2_prediction:          Prediction                  = Input(new Prediction)
    val s3_override:            Bool                        = Input(Bool())
    val s3_prediction:          Prediction                  = Input(new Prediction)
    val redirect:               Valid[BpuRedirect]          = Input(Valid(new BpuRedirect))
    val partialRollbackHasCall: Bool                        = Input(Bool())
    val partialCallBrPc:        Pc                          = Input(Pc())
    val partialCallRetPc:       Pc                          = Input(Pc())
    val mbtbResult:             Vec[Valid[Prediction]]      = Input(Vec(NumBtbResultEntries, Valid(new Prediction)))
    val providerTakenCtrs:      Vec[Valid[SaturateCounter]] = Input(Vec(NumBtbResultEntries, Valid(TageTakenCounter())))
    val ghrTail:                UInt                        = Input(UInt(64.W))
    val fromIfu:                IfuToBpuSpeIO               = Input(new IfuToBpuSpeIO)
    val train:                  BpuTrain                    = Input(new BpuTrain)
    val train_ftqIdx:           UInt                        = Input(UInt(log2Ceil(FtqSize).W))

    val sramResetDone:  Bool                     = Output(Bool())
    val toSc:           SpeToScIO                = Output(new SpeToScIO)
    val speOverrideVec: Vec[Bool]                = Output(Vec(NumBtbResultEntries, Bool()))
    val speTakenVec:    Vec[Bool]                = Output(Vec(NumBtbResultEntries, Bool()))
    val redirectMeta:   SemantageSpeRedirectMeta = Output(new SemantageSpeRedirectMeta)
    val resolveMeta:    SemantageSpeResolveMeta  = Output(new SemantageSpeResolveMeta)
  }

  val io: SemantageSpeIO = IO(new SemantageSpeIO)

  private val nosPtrBits = log2Ceil(NosSpecDepth)

  private def getWayIdx(cfiPosition: UInt): UInt      = cfiPosition(log2Ceil(SpeGehlWays), 1)
  private def pcFp9(pc: UInt): UInt                   = pc(9, 1) ^ pc(17, 9)
  private def callFp12(retPc: UInt, brPc: UInt): UInt = retPc(12, 1) ^ brPc(16, 5)
  private def indTgtFp7(tgtPc: UInt): UInt            = tgtPc(7, 1) ^ tgtPc(14, 8)

  private def foldCallHistPush(hist: UInt, fp: UInt): UInt =
    Cat(hist(CallHistLength - 5, 0), 0.U(4.W)) ^ Cat(0.U((CallHistLength - 4).W), fp(3, 0) ^ fp(7, 4))

  private def foldCallHistPop(hist: UInt, fp0: UInt): UInt =
    Cat(hist(CallHistLength - 4, 0), 0.U(3.W)) ^ Cat(0.U((CallHistLength - 3).W), fp0(2, 0) ^ "b101".U(3.W))


  /* --------------------------------------------------------------------------------------------------------------
     1. 68-Byte PPU Register Lineage Table (regProd[32] x 16-bit + rvSltMask 32-bit)
     -------------------------------------------------------------------------------------------------------------- */
  private val regProd   = RegInit(VecInit(Seq.fill(32)(0.U(16.W))))
  private val rvSltMask = RegInit(0.U(32.W))

  /* --------------------------------------------------------------------------------------------------------------
     2. Unified Speculative NOS RAS-32 + CRCU v2 (Shadow Top-3 FPs + 32e NOS + CALL->RET Fold + Partial Replay)
     -------------------------------------------------------------------------------------------------------------- */
  private val callHist  = RegInit(0.U(CallHistLength.W))
  private val callFp0   = RegInit(0.U(CallFpWidth.W))
  private val callFp1   = RegInit(0.U(CallFpWidth.W))
  private val callFp2   = RegInit(0.U(CallFpWidth.W))
  private val nosRingFp = RegInit(VecInit.fill(NosSpecDepth)(0.U(CallFpWidth.W)))
  private val nosPtr    = RegInit(0.U(nosPtrBits.W))

  private val indTgtHist = RegInit(0.U(IndTgtHistLength.W))
  private val flowGhist  = RegInit(0.U(FlowGhistLength.W))

  private def stepSpeHist(
      base:    SemantageSpeRedirectMeta,
      startPc: Pc,
      pred:    Prediction
  ): SemantageSpeRedirectMeta = {
    val next    = WireDefault(base)
    val brPc    = getCfiPcFromPosition(startPc, pred.cfiPosition).toUInt
    val retPc   = brPc + 4.U
    val fp      = callFp12(retPc, brPc)
    val isTaken = pred.taken
    val isCall  = isTaken && pred.attribute.hasPush
    val isRet   = isTaken && pred.attribute.hasPop
    val isCoSwp = isCall && isRet // Coroutine swap jalr x1, 0(x5)
    val isInd   = isTaken && pred.attribute.isIndirect && !pred.attribute.hasPop

    when(isCoSwp) {
      next.callFp0  := fp
      next.callHist := foldCallHistPush(base.callHist, fp)
    }.elsewhen(isCall) {
      next.callFp2  := base.callFp1
      next.callFp1  := base.callFp0
      next.callFp0  := fp
      next.nosPtr   := base.nosPtr + 1.U
      next.callHist := foldCallHistPush(base.callHist, fp)
    }.elsewhen(isRet) {
      val refillFp2 = nosRingFp(base.nosPtr - 3.U)
      next.callFp0  := base.callFp1
      next.callFp1  := base.callFp2
      next.callFp2  := refillFp2
      next.nosPtr   := base.nosPtr - 1.U
      next.callHist := foldCallHistPop(base.callHist, base.callFp0)
    }

    when(isInd) {
      val tgtFp = indTgtFp7(pred.target.toUInt)
      next.indTgtHist := Cat(base.indTgtHist(IndTgtHistLength - 5, 0), tgtFp(3, 0))
    }

    when(pred.attribute.isConditional || isTaken) {
      next.flowGhist := Cat(base.flowGhist(FlowGhistLength - 2, 0), isTaken)
    }
    next
  }

  private val curSnap = Wire(new SemantageSpeRedirectMeta)
  curSnap.callHist   := callHist
  curSnap.callFp0    := callFp0
  curSnap.callFp1    := callFp1
  curSnap.callFp2    := callFp2
  curSnap.nosPtr     := nosPtr
  curSnap.indTgtHist := indTgtHist
  curSnap.flowGhist  := flowGhist
  curSnap.rvSltMask  := rvSltMask
  curSnap.a0Lineage  := regProd(10)

  private val s1_baseSnap = RegEnable(curSnap, io.stageCtrl.s0_fire && io.enable)
  private val s2_baseSnap = RegEnable(s1_baseSnap, io.stageCtrl.s1_fire && io.enable)
  private val s3_baseSnap = RegEnable(s2_baseSnap, io.stageCtrl.s2_fire && io.enable)

  private val s1_postSnap = stepSpeHist(curSnap, io.s1_startPc, io.s1_prediction)
  private val s2_postSnap = stepSpeHist(s2_baseSnap, io.s2_startPc, io.s2_prediction)
  private val s3_postSnap = stepSpeHist(s3_baseSnap, io.s3_startPc, io.s3_prediction)

  // Detect intra-block CALL -> RET folding on IFU cold decode or TC-512 hot-path SPE sideband
  private val ifuHasCall = Mux(
    io.fromIfu.tcHit && io.fromIfu.tcSpe.valid,
    io.fromIfu.tcSpe.callValid,
    io.fromIfu.lanes.map(l => l.valid && l.attribute.hasPush && !l.attribute.hasPop).reduce(_ || _)
  )
  private val ifuHasRet = Mux(
    io.fromIfu.tcHit && io.fromIfu.tcSpe.valid,
    io.fromIfu.tcSpe.retValid,
    io.fromIfu.lanes.map(l => l.valid && l.attribute.hasPop && !l.attribute.hasPush).reduce(_ || _)
  )
  private val ifuIsCallRetFold = io.fromIfu.fire && io.enable && ifuHasCall && ifuHasRet
  private val ifuFoldFp = callFp12(
    io.fromIfu.blockStart(0).toUInt + 8.U,
    io.fromIfu.blockStart(0).toUInt
  )

  when(io.redirect.valid && io.enable) {
    val rMeta     = io.redirect.bits.meta.spe
    val rAttr     = io.redirect.bits.attribute
    val rTaken    = io.redirect.bits.taken
    val brPc      = io.redirect.bits.cfiPc.toUInt
    val fp        = callFp12(brPc + 4.U, brPc)
    val partialFp = callFp12(io.partialCallRetPc.toUInt, io.partialCallBrPc.toUInt)

    // Apply Partial-Rollback Preserved Prefix-CALL Replay (semantage_ras_crcu.sv v2 lines 211-225)
    val baseFp0  = Mux(io.partialRollbackHasCall, partialFp, rMeta.callFp0)
    val baseFp1  = Mux(io.partialRollbackHasCall, rMeta.callFp0, rMeta.callFp1)
    val baseFp2  = Mux(io.partialRollbackHasCall, rMeta.callFp1, rMeta.callFp2)
    val basePtr  = Mux(io.partialRollbackHasCall, rMeta.nosPtr + 1.U, rMeta.nosPtr)
    val baseHist = Mux(io.partialRollbackHasCall, foldCallHistPush(rMeta.callHist, partialFp), rMeta.callHist)

    when(io.partialRollbackHasCall) {
      nosRingFp(rMeta.nosPtr) := partialFp
    }

    when(rTaken && rAttr.hasPush && rAttr.hasPop) {
      callFp0           := fp
      callFp1           := baseFp1
      callFp2           := baseFp2
      nosPtr            := basePtr
      nosRingFp(basePtr - 1.U) := fp
      callHist          := foldCallHistPush(baseHist, fp)
    }.elsewhen(rTaken && rAttr.hasPush) {
      callFp2           := baseFp1
      callFp1           := baseFp0
      callFp0           := fp
      nosPtr            := basePtr + 1.U
      nosRingFp(basePtr) := fp
      callHist          := foldCallHistPush(baseHist, fp)
    }.elsewhen(rTaken && rAttr.hasPop) {
      callFp0  := baseFp1
      callFp1  := baseFp2
      callFp2  := nosRingFp(basePtr - 3.U)
      nosPtr   := basePtr - 1.U
      callHist := foldCallHistPop(baseHist, baseFp0)
    }.otherwise {
      callFp0  := baseFp0
      callFp1  := baseFp1
      callFp2  := baseFp2
      nosPtr   := basePtr
      callHist := baseHist
    }

    when(rTaken && rAttr.isIndirect && !rAttr.hasPop) {
      val tgtFp = indTgtFp7(io.redirect.bits.target.toUInt)
      indTgtHist := Cat(rMeta.indTgtHist(IndTgtHistLength - 5, 0), tgtFp(3, 0))
    }.otherwise {
      indTgtHist := rMeta.indTgtHist
    }
    flowGhist := Cat(rMeta.flowGhist(FlowGhistLength - 2, 0), rTaken)
  }.elsewhen(io.s3_override && io.enable) {
    callHist   := s3_postSnap.callHist
    callFp0    := s3_postSnap.callFp0
    callFp1    := s3_postSnap.callFp1
    callFp2    := s3_postSnap.callFp2
    nosPtr     := s3_postSnap.nosPtr
    when(io.s3_prediction.taken && io.s3_prediction.attribute.hasPush && !io.s3_prediction.attribute.hasPop) {
      nosRingFp(s3_baseSnap.nosPtr) := s3_postSnap.callFp0
    }
    indTgtHist := s3_postSnap.indTgtHist
    flowGhist  := s3_postSnap.flowGhist
  }.elsewhen(io.s2_override && io.enable) {
    callHist   := s2_postSnap.callHist
    callFp0    := s2_postSnap.callFp0
    callFp1    := s2_postSnap.callFp1
    callFp2    := s2_postSnap.callFp2
    nosPtr     := s2_postSnap.nosPtr
    when(io.s2_prediction.taken && io.s2_prediction.attribute.hasPush && !io.s2_prediction.attribute.hasPop) {
      nosRingFp(s2_baseSnap.nosPtr) := s2_postSnap.callFp0
    }
    indTgtHist := s2_postSnap.indTgtHist
    flowGhist  := s2_postSnap.flowGhist
  }.elsewhen(io.stageCtrl.s1_fire && io.enable) {
    val baseHist = Mux(
      ifuIsCallRetFold,
      foldCallHistPop(foldCallHistPush(s1_postSnap.callHist, ifuFoldFp), ifuFoldFp),
      s1_postSnap.callHist
    )
    callHist   := baseHist
    callFp0    := s1_postSnap.callFp0
    callFp1    := s1_postSnap.callFp1
    callFp2    := s1_postSnap.callFp2
    nosPtr     := s1_postSnap.nosPtr
    when(io.s1_prediction.taken && io.s1_prediction.attribute.hasPush && !io.s1_prediction.attribute.hasPop) {
      nosRingFp(curSnap.nosPtr) := s1_postSnap.callFp0
    }
    indTgtHist := s1_postSnap.indTgtHist
    flowGhist  := s1_postSnap.flowGhist
  }.elsewhen(ifuIsCallRetFold) {
    // Intra-block CALL->RET fold: net NOS stack delta = 0, fold CALL+RET into callHist
    callHist := foldCallHistPop(foldCallHistPush(callHist, ifuFoldFp), ifuFoldFp)
  }

  io.redirectMeta           := s3_baseSnap
  io.redirectMeta.rvSltMask := rvSltMask
  io.redirectMeta.a0Lineage := regProd(10)

  /* --------------------------------------------------------------------------------------------------------------
     3. Path B Dual-Source Closed-Loop Provenance Propagation (Cold IFU Lanes + Hot TC-512 66b SPE Sideband)
     -------------------------------------------------------------------------------------------------------------- */
  private val brOpCache = Module(new SRAMTemplate(
    new SemantageBrOpEntry(BrOpCacheTagBits),
    set = BrOpCacheSets,
    way = BrOpCacheWays,
    singlePort = false,
    shouldReset = true,
    holdRead = true,
    bypassWrite = true,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_brop")
  ))

  private def getBrOpSet(pc: UInt): UInt = pc(log2Ceil(BrOpCacheSets) + 5, 6)
  private def getBrOpTag(pc: UInt): UInt =
    pc(BrOpCacheTagBits + 5, 6) ^ pc(BrOpCacheTagBits + 11, 12)

  // Write conditional branch operand + intra-block producer lineage metadata from BOTH cold IFU and TC hot-path Block 0 into BrOpCache
  // Phase 4fix9: Unblock TC hot-path BrOpCache refills (TC accounts for ~72% of SPE batches) while guarding inBlock0 on dual-block TC hits
  private val ifuBlock0Start = io.fromIfu.blockStart(0).toUInt
  private val brOpWriteMask  = WireInit(VecInit.fill(BrOpCacheWays)(false.B))
  private val brOpWriteData  = WireInit(VecInit.fill(BrOpCacheWays)(0.U.asTypeOf(new SemantageBrOpEntry(BrOpCacheTagBits))))
  private val laneNextProd   = WireDefault(regProd)
  private val laneNextSlt    = WireDefault(VecInit(rvSltMask.asBools))

  when(io.fromIfu.fire && io.enable) {
    // Expanded RVI Instruction Stream Provenance Propagation + Intra-Block Snapshot (shared by cold IFU & TC hot-path BrOpCache refill)
    var nextProd     = WireDefault(regProd)
    var intraWritten = 0.U(32.W)
    var intraSlt     = 0.U(32.W)
    val nextSltBits  = WireDefault(VecInit(rvSltMask.asBools))
    for (k <- 0 until IBufferEnqueueWidth.min(12)) {
      val lane       = io.fromIfu.lanes(k)
      val lanePcUInt = lane.pc.toUInt
      val inBlock0   = (lanePcUInt >= ifuBlock0Start) && ((lanePcUInt - ifuBlock0Start) < FetchBlockSize.U)
      val inst       = lane.instr
      val opcode     = inst(6, 0)
      val rd         = inst(11, 7)
      val funct3     = inst(14, 12)
      val rs1        = inst(19, 15)
      val rs2        = inst(24, 20)

      val isCond = io.fromIfu.blockValid(0) && lane.valid && inBlock0 && (opcode === "b1100011".U)
      val cfiPos = getAlignedPosition(
        io.fromIfu.blockStart(0),
        ((lanePcUInt - ifuBlock0Start) >> 1)(FetchBlockInstOffsetWidth - 1, 0)
      )._1
      val way = getWayIdx(cfiPos)
      when(isCond) {
        brOpWriteMask(way)            := true.B
        brOpWriteData(way).valid      := true.B
        brOpWriteData(way).tag        := getBrOpTag(ifuBlock0Start)
        brOpWriteData(way).rs1        := rs1
        brOpWriteData(way).rs2        := rs2
        brOpWriteData(way).rs2IsZero  := rs2 === 0.U
        brOpWriteData(way).hasIntra1  := (rs1 =/= 0.U) && intraWritten(rs1)
        brOpWriteData(way).intraSlt1  := intraSlt(rs1)
        brOpWriteData(way).intraProd1 := nextProd(rs1)
        brOpWriteData(way).hasIntra2  := (rs2 =/= 0.U) && intraWritten(rs2)
        brOpWriteData(way).intraSlt2  := intraSlt(rs2)
        brOpWriteData(way).intraProd2 := nextProd(rs2)
      }

      val isLoad   = opcode === "b0000011".U
      val isOpImm  = opcode === "b0010011".U || opcode === "b0011011".U
      val isOpReg  = opcode === "b0110011".U || opcode === "b0111011".U
      val isLuiAui = opcode === "b0110111".U || opcode === "b0010111".U
      val isJal    = opcode === "b1101111".U
      val isJalr   = opcode === "b1100111".U
      val writesRd = lane.valid && (rd =/= 0.U) && (isLoad || isOpImm || isOpReg || isLuiAui || isJal || isJalr)

      val isSlt = (opcode === "b0010011".U || opcode === "b0110011".U) &&
        (funct3 === "b010".U || funct3 === "b011".U)
      val isShift = (isOpImm || isOpReg) && (funct3 === "b001".U || funct3 === "b101".U)

      val rs1Entry = nextProd(rs1)
      val rs2Entry = nextProd(rs2)
      val useRs2   = isOpReg

      val srcDirectLoad = rs1Entry(15) || (useRs2 && rs2Entry(15))
      val srcLoadChain  = rs1Entry(14) || (useRs2 && rs2Entry(14))
      val srcRetProv    = rs1Entry(13) || (useRs2 && rs2Entry(13))

      val srcKind = MuxCase(
        3.U(2.W),
        Seq(
          isLuiAui                                     -> 0.U(2.W),
          (rs1 === 2.U || rs1 === 8.U)                 -> 1.U(2.W),
          ((rs1 >= 10.U && rs1 <= 17.U) || srcRetProv) -> 2.U(2.W)
        )
      )
      val prodKind = MuxCase(
        0.U(2.W),
        Seq(
          isLoad  -> 3.U(2.W),
          isSlt   -> 2.U(2.W),
          isShift -> 1.U(2.W)
        )
      )
      val newLineage = Cat(
        isLoad,
        (!isLoad) && (srcDirectLoad || srcLoadChain),
        (!isLoad) && srcRetProv,
        srcKind,
        prodKind,
        pcFp9(lanePcUInt)
      )

      val updated = Wire(Vec(32, UInt(16.W)))
      for (r <- 0 until 32) {
        if (r == 0) {
          updated(r) := 0.U
        } else if (r == 10) {
          val isPureRet = lane.valid && lane.attribute.hasPop && !lane.attribute.hasPush
          val taintFp9  = Mux(ifuIsCallRetFold, ifuFoldFp(8, 0), callFp0(8, 0))
          val retLineage = Cat(
            false.B,
            false.B,
            true.B,
            2.U(2.W),
            0.U(2.W),
            taintFp9
          )
          updated(r) := Mux(
            isPureRet,
            retLineage,
            Mux(writesRd && rd === 10.U, newLineage, nextProd(10))
          )
        } else {
          updated(r) := Mux(writesRd && rd === r.U, newLineage, nextProd(r))
        }
      }
      when(writesRd) {
        nextSltBits(rd) := isSlt
      }
      when(lane.valid && lane.attribute.hasPop && !lane.attribute.hasPush) {
        nextSltBits(10) := false.B
      }
      val rdOH = UIntToOH(rd, 32)
      intraWritten = Mux(writesRd, intraWritten | rdOH, intraWritten)
      intraSlt     = Mux(writesRd, Mux(isSlt, intraSlt | rdOH, intraSlt & (~rdOH).asUInt), intraSlt)
      nextProd     = updated
    }
    for (k <- 12 until IBufferEnqueueWidth.min(16)) {
      val lane       = io.fromIfu.lanes(k)
      val lanePcUInt = lane.pc.toUInt
      val inBlock0   = (lanePcUInt >= ifuBlock0Start) && ((lanePcUInt - ifuBlock0Start) < FetchBlockSize.U)
      val rs1        = lane.instr(19, 15)
      val rs2        = lane.instr(24, 20)
      val isCond     = io.fromIfu.blockValid(0) && lane.valid && inBlock0 && (lane.instr(6, 0) === "b1100011".U)
      val cfiPos     = getAlignedPosition(
        io.fromIfu.blockStart(0),
        ((lanePcUInt - ifuBlock0Start) >> 1)(FetchBlockInstOffsetWidth - 1, 0)
      )._1
      val way = getWayIdx(cfiPos)
      when(isCond) {
        brOpWriteMask(way)            := true.B
        brOpWriteData(way).valid      := true.B
        brOpWriteData(way).tag        := getBrOpTag(ifuBlock0Start)
        brOpWriteData(way).rs1        := rs1
        brOpWriteData(way).rs2        := rs2
        brOpWriteData(way).rs2IsZero  := rs2 === 0.U
        brOpWriteData(way).hasIntra1  := (rs1 =/= 0.U) && intraWritten(rs1)
        brOpWriteData(way).intraSlt1  := intraSlt(rs1)
        brOpWriteData(way).intraProd1 := nextProd(rs1)
        brOpWriteData(way).hasIntra2  := (rs2 =/= 0.U) && intraWritten(rs2)
        brOpWriteData(way).intraSlt2  := intraSlt(rs2)
        brOpWriteData(way).intraProd2 := nextProd(rs2)
      }
    }
    laneNextProd := nextProd
    laneNextSlt  := nextSltBits
  }

  // Phase 4fix10b: Uniformly update regProd/rvSltMask from full laneNextProd on BOTH cold IFU and TC hot-path
  // (eliminates stale isLoad bits left when TC sideband dropped ALU/ADDI/LUI/JAL register writes).
  when(io.redirect.valid && io.enable) {
    rvSltMask   := io.redirect.bits.meta.spe.rvSltMask
    regProd(10) := io.redirect.bits.meta.spe.a0Lineage
    regProd(0)  := 0.U
  }.elsewhen(io.fromIfu.fire && io.enable) {
    regProd    := laneNextProd
    regProd(0) := 0.U
    rvSltMask  := Cat(laneNextSlt.reverse)
  }

  brOpCache.io.w.apply(
    valid = io.fromIfu.fire && brOpWriteMask.asUInt.orR && io.enable,
    data = brOpWriteData,
    setIdx = getBrOpSet(ifuBlock0Start),
    waymask = brOpWriteMask.asUInt
  )

  /* --------------------------------------------------------------------------------------------------------------
     4. Native Semantic-SC Feature Extraction (Phase 4fix11a: External GEHL SRAMs Removed -> Native SC Tables)
     -------------------------------------------------------------------------------------------------------------- */
  io.sramResetDone := brOpCache.io.resetDone

  private val s0_fire   = io.stageCtrl.s0_fire && io.enable
  private val s1_fire   = io.stageCtrl.s1_fire && io.enable
  private val s2_fire   = io.stageCtrl.s2_fire && io.enable
  private val s0_pcUInt = io.startPc.toUInt
  private val s1_pcUInt = io.s1_startPc.toUInt

  brOpCache.io.r.apply(s0_fire, getBrOpSet(s0_pcUInt))

  // S0: Pure-FF CRCU call-stack + IFFU indirect-target fingerprint (64 bits, zero-bubble for native 4-Bank SC)
  private val s0_crcuFlowFeat   = Cat(callHist(27, 0), callFp0(11, 0), callFp1(7, 0), indTgtHist(15, 0))
  private val s0_hasCrcuFlowCtx = (callHist =/= 0.U) || (callFp0 =/= 0.U) || (indTgtHist =/= 0.U)

  private val s1_brOps   = brOpCache.io.r.resp.data
  private val s1_brOpTag = getBrOpTag(s1_pcUInt)
  private val s1_ghrTail = RegEnable(io.ghrTail, s0_fire)

  private def packSemanticFeat(op: SemantageBrOpEntry, hit: Bool, ghist16: UInt): UInt = {
    val rs1      = Mux(hit, op.rs1, 0.U)
    val rs2      = Mux(hit, op.rs2, 0.U)
    val cmpZero  = Mux(hit, op.rs2IsZero || (rs2 === 0.U), false.B)
    // Zero-lag intra-block static producer lineage when available, or rollback-safe a0Lineage for x10.
    val p1       = Mux(hit && op.hasIntra1, op.intraProd1, Mux(hit && rs1 === 10.U, regProd(10), 0.U(16.W)))
    val p2       = Mux(hit && op.hasIntra2, op.intraProd2, Mux(hit && rs2 === 10.U, regProd(10), 0.U(16.W)))
    val slt1     = Mux(hit && op.hasIntra1, op.intraSlt1, rvSltMask(rs1))
    val slt2     = Mux(hit && op.hasIntra2, op.intraSlt2, rvSltMask(rs2))
    val sltSrc   = hit && (slt1 || (!cmpZero && slt2))
    val spRel    = hit && (rs1 === 2.U || rs1 === 8.U || p1(12, 11) === 1.U)
    val argSrc   = hit && ((rs1 >= 10.U && rs1 <= 17.U) || (!cmpZero && rs2 >= 10.U && rs2 <= 17.U))
    val retDep   = hit && (rs1 === 10.U || p1(13) || (!cmpZero && p2(13)))
    val loadDep  = hit && (p1(15) || p1(14) || (!cmpZero && (p2(15) || p2(14))))
    val loadLoad = hit && !cmpZero && (p1(15) || p1(14)) && (p2(15) || p2(14))
    val abi16    = Cat(sltSrc, spRel, argSrc, retDep, loadDep, loadLoad, cmpZero, hit, rs1(3, 0), rs2(3, 0))
    val flow16   = Cat(p1(12, 9), p2(12, 9), p1(7, 4), p2(7, 4))
    val sig16    = Cat(p1(8, 1), p2(8, 1))
    Cat(ghist16, abi16, flow16, sig16)
  }

  private val s1_brOpHits = VecInit((0 until SpeGehlWays).map { w =>
    s1_brOps(w).valid && s1_brOps(w).tag === s1_brOpTag
  })
  private val s1_semFeats = VecInit((0 until SpeGehlWays).map { w =>
    Mux(s1_brOpHits(w), packSemanticFeat(s1_brOps(w), true.B, s1_ghrTail(15, 0)), 0.U(64.W))
  })
  private val s1_mergedSemFeat = Mux(s1_brOpHits.asUInt.orR, PriorityMux(s1_brOpHits, s1_semFeats), 0.U(64.W))
  private val s2_brOpHitMask   = RegEnable(s1_brOpHits.asUInt, 0.U(SpeGehlWays.W), s1_fire)

  io.toSc.enable            := io.enable
  io.toSc.s0_crcuFlowFeat   := s0_crcuFlowFeat
  io.toSc.s0_hasCrcuFlowCtx := s0_hasCrcuFlowCtx
  io.toSc.s1_ppuFeat        := s1_mergedSemFeat
  io.toSc.s1_brOpHitMask    := s1_brOpHits.asUInt

  io.speOverrideVec := VecInit.fill(NumBtbResultEntries)(false.B)
  io.speTakenVec    := VecInit.fill(NumBtbResultEntries)(false.B)
  io.resolveMeta    := 0.U.asTypeOf(new SemantageSpeResolveMeta)

  /* *** Performance Telemetry *** */
  XSPerfAccumulate("semantage_spe_ifu_batches", io.fromIfu.fire && io.enable)
  XSPerfAccumulate("semantage_spe_tc_hot_batches", io.fromIfu.fire && io.enable && io.fromIfu.tcHit && io.fromIfu.tcSpe.valid)
  XSPerfAccumulate("semantage_spe_call_ret_fold", ifuIsCallRetFold)
  XSPerfAccumulate("semantage_spe_partial_call_replay", io.redirect.valid && io.enable && io.partialRollbackHasCall)
  XSPerfAccumulate("semantage_spe_ret_a0_taint", io.fromIfu.fire && io.enable && ifuHasRet)
  XSPerfAccumulate("semantage_spe_brop_write", io.fromIfu.fire && io.enable && brOpWriteMask.asUInt.orR)
  XSPerfAccumulate("semantage_spe_brop_hit", s2_fire && s2_brOpHitMask.orR)
}
