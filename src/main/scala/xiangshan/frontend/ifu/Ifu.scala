// Copyright (c) 2024-2025 Beijing Institute of Open Source Chip (BOSC)
// Copyright (c) 2020-2025 Institute of Computing Technology, Chinese Academy of Sciences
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

package xiangshan.frontend.ifu

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.HasCircularQueuePtrHelper
import utility.HasPerfEvents
import utility.InstSeqNum
import utility.PerfCCT
import utility.UIntToMask
import utility.ValidHold
import utility.XORFold
import utility.XSError
import utility.XSPerfAccumulate
import utils.DuplicateInit
import xiangshan.FrontendTdataDistributeIO
import xiangshan.TriggerAction
import xiangshan.cache.mmu.HasTlbConst
import xiangshan.frontend.BackendRedirectTopdown
import xiangshan.frontend.ExceptionType
import xiangshan.frontend.FetchToIBuffer
import xiangshan.frontend.FrontendRedirect
import xiangshan.frontend.FtqToIfuIO
import xiangshan.frontend.FtqToIfuTcPeekEntry
import xiangshan.frontend.GuardedPc
import xiangshan.frontend.ftq.FtqPtr
import xiangshan.frontend.ICacheToIfuIO
import xiangshan.frontend.IfuToBackendIO
import xiangshan.frontend.IfuToFtqIO
import xiangshan.frontend.IfuToGpAddrMem
import xiangshan.frontend.IfuToInstrUncacheIO
import xiangshan.frontend.InstrUncacheToIfuIO
import xiangshan.frontend.PreDecodeInfo
import xiangshan.frontend.bpu.BranchAttribute
import xiangshan.frontend.bpu.semantage.IfuToBpuSpeIO
import xiangshan.frontend.bpu.semantage.SemantageTraceCache
import xiangshan.frontend.ibuffer.IBufPtr

class Ifu(implicit p: Parameters) extends IfuModule
    with PreDecodeHelper
    with IfuHelper
    with HasCircularQueuePtrHelper
    with HasPerfEvents
    with HasTlbConst {

  class IfuIO(implicit p: Parameters) extends IfuBundle {
    // Ftq: request / write back
    val fromFtq: FtqToIfuIO = Flipped(new FtqToIfuIO)
    val toFtq:   IfuToFtqIO = new IfuToFtqIO

    // ICache: response
    val fromICache: ICacheToIfuIO = Flipped(new ICacheToIfuIO)

    // Uncache: mmio request / response
    val toUncache:   IfuToInstrUncacheIO = new IfuToInstrUncacheIO
    val fromUncache: InstrUncacheToIfuIO = Flipped(new InstrUncacheToIfuIO)

    // IBuffer: enqueue
    val toIBuffer:    DecoupledIO[FetchToIBuffer] = DecoupledIO(new FetchToIBuffer)
    val ibufferEmpty: Bool                        = Input(Bool())

    // Backend: gpaMem
    val toBackend:    IfuToBackendIO = new IfuToBackendIO
    val backendEmpty: Bool           = Input(Bool())

    // debug extension: frontend trigger
    val frontendTrigger: FrontendTdataDistributeIO = Flipped(new FrontendTdataDistributeIO)

    // Backend: csr control & 1-cycle FENCE.I / SFENCE.VMA / SATP coherency flush
    val csrFsIsOff:     Bool = Input(Bool())
    val coherencyFlush: Bool = Input(Bool())

    // Topdown analysis
    val backendRedirectTopdown: BackendRedirectTopdown = Input(new BackendRedirectTopdown)

    // Wangjie SEMANTAGE Path B Zero-Backend-Forwarding Predecode/Expanded Instruction Stream -> BPU SPE
    val toBpuSpe: IfuToBpuSpeIO = Output(new IfuToBpuSpeIO)
  }
  val io: IfuIO = IO(new IfuIO)

  // submodule
  private val instrBoundary      = Module(new InstrBoundary)
  private val predChecker        = Module(new PredChecker)
  private val frontendTrigger    = Module(new FrontendTrigger)
  private val rvcExpanders       = Seq.fill(IBufferEnqueueWidth)(Module(new RvcExpander))
  private val perfAnalyzer       = Module(new IfuPerfAnalysis)
  private val uncacheUnit        = Module(new IfuUncacheUnit)
  private val uncacheRvcExpander = Module(new RvcExpander)
  private val traceCache         = Module(new SemantageTraceCache)

  // alias
  private val (toFtq, fromFtq) = (io.toFtq, io.fromFtq)
  private val (checkerIn, checkerOutStage1, checkerOutStage2) =
    (predChecker.io.req, predChecker.io.resp.stage1Out, predChecker.io.resp.stage2Out)

  private val s0_ready, s1_ready, s2_ready = WireInit(false.B)
  private val s0_fire, s1_fire, s2_fire    = WireInit(false.B)
  private val s0_flush, s1_flush, s2_flush = WireInit(false.B)
  private val s0_flushFromBpu              = Wire(Bool())

  private val backendRedirect             = WireInit(false.B)
  private val wbRedirect, uncacheRedirect = WireInit(0.U.asTypeOf(new IfuRedirectInternal))

  private val s2_wbNotFlush = WireInit(false.B)
  private val wbValidWire   = WireInit(false.B)

  // Phase 2.5: 3.0 GHz Pipelined Front-of-ICache TC-512 Fast Path (F0 -> F1 TagCmp -> F1.5 RegHit -> F2 Align)
  private val enableTcTrueBypass =
    (frontendParameters.bpuParameters.semantageParameters.EnableTraceCache &&
      frontendParameters.bpuParameters.semantageParameters.EnableTcTrueBypass).B
  private val tcFastS0Fire     = WireInit(false.B)
  private val tcFastS0Squash   = WireInit(false.B)
  private val tcFastS0Req      = WireInit(0.U.asTypeOf(new FtqToIfuTcPeekEntry))
  private val tcFastS1Flush    = WireInit(false.B)
  private val tcFastS15Fire    = WireInit(false.B)
  private val tcFastS15Hold    = WireInit(false.B)
  private val tcFastS15Flush   = WireInit(false.B)
  private val tcFastS15UopCnt  = WireInit(0.U((log2Ceil(FetchBlockInstNum) + 1).W))
  private val s2_tcFastValid   = WireInit(false.B)
  private val s2_tcFastFlush   = WireInit(false.B)
  private val s2_tcFastUopCnt  = WireInit(0.U((log2Ceil(FetchBlockInstNum) + 1).W))

  backendRedirect := fromFtq.redirect.valid
  s2_flush        := backendRedirect || (wbRedirect.valid && !s2_wbNotFlush)
  s1_flush        := backendRedirect || uncacheRedirect.valid || wbRedirect.valid
  s0_flush        := s1_flush || s0_flushFromBpu

  /* --------------------------------------------------------------------------------------------------------------
     stage 0
     - get req from ICacheMainPipe
     - get instruction boundary
     - compact instructions
     -------------------------------------------------------------------------------------------------------------- */

  private val s0_valid = io.fromICache.req.valid

  s0_fire := s0_valid && s1_ready && !s0_flush

  io.fromICache.req.ready := s1_ready || s0_flush

  private val s0_fetchBlock = VecInit(io.fromICache.req.bits.info.map(req => Wire(new FetchBlock).fromICacheReq(req)))

  dontTouch(s0_fetchBlock)

  private val s0_ifuData    = Wire(new IfuData).fromICacheReq(io.fromICache.req.bits)
  private val s0_icacheMeta = VecInit(io.fromICache.req.bits.info.map(_.icacheMeta))

  s0_flushFromBpu := fromFtq.flushFromBpu.shouldFlushByStage3(s0_fetchBlock(0).ftqIdx, s0_valid)

  private val s0_prevEndIsHalfRvi = RegInit(false.B)

  // Wangjie Rev 4.0 TC-512 Stage-0 Parallel Lookup (single aligned self-contained cacheable fetch block)
  private val s0_tcEligible = s0_fire &&
    s0_fetchBlock(0).valid && !s0_fetchBlock(1).valid &&
    !s0_prevEndIsHalfRvi &&
    !s0_icacheMeta(0).isUncache &&
    s0_icacheMeta(0).exception.isNone &&
    !s0_icacheMeta(0).isBackendException &&
    !s0_icacheMeta(0).hasSatpFlush

  traceCache.io.enable         := frontendParameters.bpuParameters.semantageParameters.EnableTraceCache.B
  traceCache.io.coherencyFlush := io.coherencyFlush
  traceCache.io.s0_reqValid    := tcFastS0Fire || s0_tcEligible
  traceCache.io.s0_stall       := false.B
  traceCache.io.s0_flush       := Mux(tcFastS0Fire, false.B, s0_flush)
  traceCache.io.s0_squash      := tcFastS0Squash
  traceCache.io.s0_startPc     := Mux(tcFastS0Fire, tcFastS0Req.startVAddr.unGuard, s0_fetchBlock(0).startVAddr.unGuard)
  traceCache.io.s0_endOffset   := Mux(tcFastS0Fire, tcFastS0Req.endOffset, s0_fetchBlock(0).takenCfiOffset.bits)
  traceCache.io.s0_taken       := Mux(tcFastS0Fire, tcFastS0Req.taken, s0_fetchBlock(0).takenCfiOffset.valid)
  traceCache.io.s0_fsIsOff     := io.csrFsIsOff

  private val s0_totalEndPos = Mux(
    s0_fetchBlock(1).valid,
    (s0_fetchBlock(1).takenCfiOffset.bits + s0_fetchBlock(0).size)(FetchBlockInstOffsetWidth - 1, 0),
    s0_fetchBlock(0).takenCfiOffset.bits
  )

  instrBoundary.io.req.valid               := s0_valid
  instrBoundary.io.req.fetchBlock          := s0_fetchBlock
  instrBoundary.io.req.ifuData             := s0_ifuData
  instrBoundary.io.req.firstInstrIsHalfRvi := s0_prevEndIsHalfRvi
  instrBoundary.io.req.totalEndPos         := s0_totalEndPos

  private val s0_firstEndIsHalfRvi = instrBoundary.io.resp.firstEndIsHalfRvi
  private val s0_totalEndIsHalfRvi = instrBoundary.io.resp.totalEndIsHalfRvi
  private val s0_rawInstrVec       = instrBoundary.io.resp.rawInstrVec
  private val s0_instrEndMask      = instrBoundary.io.resp.instrEndMask
  private val s0_rawInstrValid     = VecInit(s0_rawInstrVec.map(_.valid)).asUInt
  private val s0_firstRange        = s0_ifuData.firstRange
  private val s0_totalRange        = s0_ifuData.totalRange

  // When invalidTaken is true, we can not flush s2_prevLastIsHalfRvi because the fetch block after it is fall-through.
  when(backendRedirect) {
    s0_prevEndIsHalfRvi := false.B
  }.elsewhen(wbRedirect.valid) {
    s0_prevEndIsHalfRvi := wbRedirect.halfRviInfo.valid
  }.elsewhen(uncacheRedirect.valid) {
    s0_prevEndIsHalfRvi := uncacheRedirect.halfRviInfo.valid
  }.elsewhen(s0_fire && !(s0_icacheMeta(0).isUncache && s0_icacheMeta(0).exception.isNone)) {
    s0_prevEndIsHalfRvi := s0_totalEndIsHalfRvi
  }

  // s0_instrCount is a speculative one, it can be overridden due to s1 icache corrupt or pred find invalid taken
  // it is used to calculate whether ibuffer can enqueue, so the restraint is RegEnable(s0_instrCount) >= s1_instrCount
  private val s0_instrCount       = PopCount(s0_instrEndMask.asUInt & s0_totalRange)
  private val s0_rawFirstData     = io.fromICache.req.bits.info(0).data
  private val s0_rawSecondData    = io.fromICache.req.bits.info(1).data
  private val s0_firstEndIndex    = io.fromICache.req.bits.info(0).endIndex
  private val s0_secondEndIndex   = io.fromICache.req.bits.info(1).endIndex
  private val s0_secondStartIndex = Wire(UInt(log2Ceil(ICacheLineBytes / instBytes).W))
  s0_secondStartIndex :=
    io.fromICache.req.bits.info(1).startVAddr(log2Ceil(ICacheLineBytes / instBytes), instOffsetBits)
  /* --------------------------------------------------------------------------------------------------------------
     stage 1
     - cat half rvi instruction
     - generate instruction PC
     -------------------------------------------------------------------------------------------------------------- */

  private val s1_valid = ValidHold(s0_fire && !s0_flush, s1_fire, s1_flush)

  s1_fire  := s1_valid && s2_ready
  s1_ready := s1_fire || !s1_valid

  private val s1_fetchBlock        = RegEnable(s0_fetchBlock, s0_fire)
  private val s1_totalEndPos       = RegEnable(s0_totalEndPos, s0_fire)
  private val s1_rawInstrValid     = RegEnable(s0_rawInstrValid, s0_fire)
  private val s1_instrEndMask      = RegEnable(s0_instrEndMask, s0_fire)
  private val s1_firstRange        = RegEnable(s0_firstRange, s0_fire)
  private val s1_totalRange        = RegEnable(s0_totalRange, s0_fire)
  private val s1_compactedInstrVec = compact(s0_rawInstrVec, s0_fire)
  // The pre-calculated enqueue amount required when estimating whether the IBuffer can be enqueued.
  private val s1_specInstrCount    = RegEnable(s0_instrCount, s0_fire)
  private val s1_firstEndIsHalfRvi = RegEnable(s0_firstEndIsHalfRvi, s0_fire)
  private val s1_totalEndIsHalfRvi = RegEnable(s0_totalEndIsHalfRvi, s0_fire)
  // Used to compute the sequence number of valid instructions.
  private val s1_firstRawInstrValid = s1_rawInstrValid & s1_firstRange
  private val s1_totalRawInstrValid = s1_rawInstrValid & s1_totalRange
  // Used to compute the count of valid instructions within the fetch range.
  private val s1_firstRawInstrEndMask = s1_instrEndMask.asUInt & s1_firstRange
  private val s1_invalidTaken = VecInit(
    s1_fetchBlock(0).takenCfiOffset.valid && s1_firstEndIsHalfRvi,
    s1_fetchBlock(1).valid && s1_fetchBlock(1).takenCfiOffset.valid && s1_totalEndIsHalfRvi
  )
  private val s1_predTakenIdx = VecInit(
    PopCount(s1_firstRawInstrValid) - 1.U,
    PopCount(s1_totalRawInstrValid) - 1.U
  )

  private val s1_prevIBufEnqPtrDup  = RegInit(DuplicateInit(Seq("instr", "valid"), 0.U.asTypeOf(new IBufPtr)))
  private val s1_prevEndHalfRviInfo = RegInit(0.U.asTypeOf(Valid(new EndHalfRviInfo)))

  private val s1_firstICacheData  = RegEnable(s0_rawFirstData, s0_fire)
  private val s1_secondICacheData = RegEnable(s0_rawSecondData, s0_fire)
  private val s1_firstEndIndex    = RegEnable(s0_firstEndIndex, s0_fire)
  private val s1_secondEndIndex   = RegEnable(s0_secondEndIndex, s0_fire)
  private val s1_secondStartIndex = RegEnable(s0_secondStartIndex, s0_fire)
  private val s1_rawFirstData     = cutICacheData(s1_firstICacheData)
  private val s1_rawSecondData    = cutICacheData(s1_secondICacheData)

  private val s1_icacheMetaIn = RegEnable(s0_icacheMeta, s0_fire)
  private val s1_instrVec     = s1_compactedInstrVec

  // ICache mainPipe send parity check result 1 cycle after io.fromICache.req.fire, here merge into icacheMeta.
  // for better timing.
  private val s1_icacheMeta = WireDefault(s1_icacheMetaIn)
  s1_icacheMeta.zipWithIndex.foreach { case (meta, i) =>
    meta.exception := s1_icacheMetaIn(i).exception || ExceptionType.fromEcc(
      io.fromICache.corrupt(i).reduce(_ || _), // FIXME: how to distinguish between Ecc failures in different cachelines
      s1_valid
    )
  }

  private val s1_exception = (s1_icacheMeta zip s1_fetchBlock).map { case (meta, fb) =>
    meta.exception.hasException && fb.valid
  }

  private val s1_firstInstrCount = PopCount(s1_firstRawInstrEndMask)
  private val s1_instrCount = MuxCase(
    s1_specInstrCount,
    Seq(
      s1_exception(0)    -> 1.U((log2Ceil(FetchBlockInstNum) + 1).W),
      s1_invalidTaken(0) -> s1_firstInstrCount,
      s1_exception(1)    -> (s1_firstInstrCount +& 1.U)
    )
  )
  require(isPow2(FetchBlockInstNum), s"FetchBlockInstNum ($FetchBlockInstNum) must be a power of two")
  private val s1_instrValid =
    Mux(
      s1_instrCount(log2Ceil(FetchBlockInstNum)),
      Fill(FetchBlockInstNum, true.B),
      UIntToMask(s1_instrCount(log2Ceil(FetchBlockInstNum) - 1, 0), FetchBlockInstNum)
    )

  private val s1_predTakenMask = VecInit((0 until FetchPorts).map { i =>
    Mux(
      s1_fetchBlock(i).valid && s1_fetchBlock(i).takenCfiOffset.valid,
      UIntToOH(s1_predTakenIdx(i), FetchBlockInstNum),
      0.U(FetchBlockInstNum.W)
    )
  })
  private val s1_mergedPredTakenMask = s1_predTakenMask(0) | s1_predTakenMask(1)
  dontTouch(s1_mergedPredTakenMask)

  private val s1_invalidTakenMask = VecInit((0 until FetchPorts).map { i =>
    Mux(
      s1_fetchBlock(i).valid && s1_invalidTaken(i),
      s1_predTakenMask(i),
      0.U(FetchBlockInstNum.W)
    )
  })
  private val s1_mergedInvalidTakenMask = s1_invalidTakenMask(0) | s1_invalidTakenMask(1)
  dontTouch(s1_mergedInvalidTakenMask)

  private val s1_alignShiftInstrNum    = s1_prevIBufEnqPtrDup("instr").value(1, 0)
  private val s1_alignShiftValidNum    = s1_prevIBufEnqPtrDup("valid").value(1, 0)
  private val s1_baseAlignedInstrVec   = align(s1_instrVec, s1_alignShiftInstrNum)
  private val s1_baseAlignedInstrPcVec = VecInit(s1_baseAlignedInstrVec.map(instr => getInstrPc(instr, s1_fetchBlock)))
  private val s1_alignedInstrValid     = (s1_instrValid << s1_alignShiftValidNum).pad(IBufferEnqueueWidth)
  private val s1_alignedPredTakenMask  = (s1_mergedPredTakenMask << s1_alignShiftValidNum).pad(IBufferEnqueueWidth)
  private val s1_alignedInvalidTakenMask = (s1_mergedInvalidTakenMask << s1_alignShiftValidNum).pad(IBufferEnqueueWidth)

  private val s1_icacheExceptionIdx = Mux(
    s1_icacheMeta(0).exception.hasException,
    s1_alignShiftInstrNum,
    s1_alignShiftInstrNum +& s1_firstInstrCount
  )

  private val s1_firstEndPos     = s1_fetchBlock(0).takenCfiOffset.bits
  private val s1_firstEndHalfRvi = Wire(Valid(new EndHalfRviInfo))
  s1_firstEndHalfRvi.valid     := s1_firstEndIsHalfRvi
  s1_firstEndHalfRvi.bits.pc   := s1_fetchBlock(0).startVAddr + (s1_firstEndPos << 1).asUInt
  s1_firstEndHalfRvi.bits.data := s1_rawFirstData(s1_firstEndIndex)(15, 0)

  private val s1_secondEndHalfRviData = s1_rawSecondData(s1_secondEndIndex)(15, 0)
  private val s1_totalEndHalfRvi      = Wire(Valid(new EndHalfRviInfo))
  s1_totalEndHalfRvi.valid := s1_totalEndIsHalfRvi
  s1_totalEndHalfRvi.bits.pc := Mux(
    s1_fetchBlock(1).valid,
    s1_fetchBlock(1).startVAddr + ((s1_fetchBlock(1).takenCfiOffset.bits) << 1),
    s1_firstEndHalfRvi.bits.pc
  )
  s1_totalEndHalfRvi.bits.data := Mux(s1_fetchBlock(1).valid, s1_secondEndHalfRviData, s1_firstEndHalfRvi.bits.data)
  private val s1_secondStartRviData = s1_rawSecondData(s1_secondStartIndex)(15, 0)

  private val s1_baseInstrData = genBaseInstrData(
    s1_baseAlignedInstrVec,
    s1_rawFirstData,
    s1_rawSecondData,
    s1_secondStartRviData
  )
  private val s1_alignedInstrPcVec = WireDefault(s1_baseAlignedInstrPcVec)
  private val s1_alignedInstrVec   = WireDefault(s1_baseAlignedInstrVec)

  for (i <- 0 until IBufferEnqueueWidth) {
    s1_alignedInstrVec(i).valid        := s1_alignedInstrValid(i)
    s1_alignedInstrVec(i).isPredTaken  := s1_alignedPredTakenMask(i)
    s1_alignedInstrVec(i).invalidTaken := s1_alignedInvalidTakenMask(i)
    s1_alignedInstrVec(i).data         := s1_baseInstrData(i)
    s1_alignedInstrVec(i).endOffset := Mux(
      !s1_baseAlignedInstrVec(i).blockSel && s1_baseAlignedInstrVec(i).isCrossBlockInstr,
      0.U,
      s1_baseAlignedInstrVec(i).endOffset
    )
  }

  for (i <- 0 until IfuAlignWidth) {
    when((s1_alignShiftInstrNum === i.U) && s1_prevEndHalfRviInfo.valid) {
      s1_alignedInstrPcVec(i)                := s1_prevEndHalfRviInfo.bits.pc
      s1_alignedInstrVec(i).data             := Cat(s1_baseInstrData(i)(15, 0), s1_prevEndHalfRviInfo.bits.data)
      s1_alignedInstrVec(i).isPrevEndHalfRvi := s1_prevEndHalfRviInfo.valid
      s1_alignedInstrVec(i).endOffset        := 0.U
    }
  }
  // To facilitate compilation optimization and reduce the generation of redundant data.
  s1_alignedInstrVec(IBufferEnqueueWidth - 1) := 0.U.asTypeOf(new Instruction)

  private val s1_alignedFoldPc =
    VecInit(s1_alignedInstrPcVec.map(i => XORFold(i(VAddrBits - 1, 1), MemPredPCWidth)))

  // backendRedirect has the highest priority
  when(backendRedirect) {
    s1_prevEndHalfRviInfo.bits := 0.U.asTypeOf(new EndHalfRviInfo)
  }.elsewhen(wbRedirect.valid) {
    s1_prevEndHalfRviInfo.bits := wbRedirect.halfRviInfo.bits
  }.elsewhen(uncacheRedirect.valid) {
    s1_prevEndHalfRviInfo.bits := uncacheRedirect.halfRviInfo.bits
  }.elsewhen(s1_fire) {
    s1_prevEndHalfRviInfo.bits := s1_totalEndHalfRvi.bits
  }
  when(s0_fire) {
    s1_prevEndHalfRviInfo.valid := s0_prevEndIsHalfRvi
  }

  when(backendRedirect) {
    s1_prevIBufEnqPtrDup := 0.U.asTypeOf(new IBufPtr)
  }.elsewhen(wbRedirect.valid) {
    s1_prevIBufEnqPtrDup := wbRedirect.prevIBufEnqPtr + wbRedirect.instrCount
  }.elsewhen(uncacheRedirect.valid) {
    s1_prevIBufEnqPtrDup := uncacheRedirect.prevIBufEnqPtr + uncacheRedirect.instrCount
  }.elsewhen(tcFastS15Fire) {
    s1_prevIBufEnqPtrDup := s1_prevIBufEnqPtrDup.head + tcFastS15UopCnt
  }.elsewhen(s1_fire && !(s1_icacheMeta(0).isUncache && s1_icacheMeta(0).exception.isNone)) {
    s1_prevIBufEnqPtrDup := s1_prevIBufEnqPtrDup.head + s1_instrCount
  }

  // useUncacheFetch controls whether the instruction fetch operation follows the uncache control logic.
  private val s1_useUncacheFetch = s1_valid && s1_icacheMeta(0).isUncache && s1_icacheMeta(0).exception.isNone

  private val s1_alignedPdInfoVec     = Wire(Vec(IBufferEnqueueWidth, new PreDecodeInfo))
  private val s1_alignedJumpOffsetVec = Wire(Vec(IBufferEnqueueWidth, GuardedPc()))
  for (i <- 0 until IBufferEnqueueWidth) {
    val alignedInstr = s1_alignedInstrVec(i)
    val alignedValid = s1_alignedInstrValid(i)
    val jalOffset    = getJalOffset(alignedInstr.data, alignedInstr.isRvc)
    val brOffset     = getBrOffset(alignedInstr.data, alignedInstr.isRvc)
    val attribute    = BranchAttribute.decode(alignedInstr.data, alignedValid && s1_valid)
    s1_alignedPdInfoVec(i).valid       := alignedValid
    s1_alignedPdInfoVec(i).isRVC       := alignedInstr.isRvc
    s1_alignedPdInfoVec(i).brAttribute := Mux(alignedValid, attribute, BranchAttribute.None)
    s1_alignedJumpOffsetVec(i)         := Mux(s1_alignedPdInfoVec(i).isBr, brOffset, jalOffset)
  }
  /* --------------------------------------------------------------------------------------------------------------
     stage 2
     - expand instructions
     - pre decode
     - check
     - process uncache req
     -------------------------------------------------------------------------------------------------------------- */

  // assign later
  private val s2_valid       = WireInit(false.B)
  private val s2_firstValid  = ValidHold(s1_fire && !s1_flush && s1_fetchBlock(0).valid, s2_fire, s2_flush)
  private val s2_secondValid = ValidHold(s1_fire && !s1_flush && s1_fetchBlock(1).valid, s2_fire, s2_flush)
  private val s2_fetchBlock  = RegEnable(s1_fetchBlock, s1_fire)
  dontTouch(s2_fetchBlock)

  private val s2_prevIBufEnqPtr       = RegEnable(s1_prevIBufEnqPtrDup.head, s1_fire || tcFastS15Fire)
  private val s2_prevEndIsHalfRviInfo = RegEnable(s1_prevEndHalfRviInfo, s1_fire)
  private val s2_firstEndHalfRvi      = RegEnable(s1_firstEndHalfRvi, s1_fire)
  private val s2_totalEndHalfRvi      = RegEnable(s1_totalEndHalfRvi, s1_fire)

  private val s2_instrCount           = RegEnable(s1_instrCount, s1_fire)
  private val s2_alignedInstrValid    = RegEnable(s1_alignedInstrValid, s1_fire)
  private val s2_icacheMeta           = RegEnable(s1_icacheMeta, s1_fire)
  private val s2_alignedInstrVec      = RegEnable(s1_alignedInstrVec, s1_fire)
  private val s2_alignedInstrPcVec    = RegEnable(s1_alignedInstrPcVec, s1_fire)
  private val s2_alignedFoldPc        = RegEnable(s1_alignedFoldPc, s1_fire)
  private val s2_alignedPdInfoVec     = RegEnable(s1_alignedPdInfoVec, s1_fire)
  private val s2_alignedJumpOffsetVec = RegEnable(s1_alignedJumpOffsetVec, s1_fire)

  private val s2_icacheExceptionIdx = RegEnable(s1_icacheExceptionIdx, s1_fire)

  s2_fire := io.toIBuffer.fire
  dontTouch(s2_fire)

  private val s2_alignShiftNum = s2_prevIBufEnqPtr.value(1, 0)
  dontTouch(s2_alignShiftNum)

  rvcExpanders.zipWithIndex.foreach { case (expander, i) =>
    expander.io.in      := s2_alignedInstrVec(i).data
    expander.io.fsIsOff := io.csrFsIsOff
  }

  private val s2_expandedInstrDataVec = VecInit(rvcExpanders.map { expander =>
    Mux(expander.io.ill, expander.io.in, expander.io.out.bits)
  })
  dontTouch(s2_expandedInstrDataVec)

  private val s2_expandedInstrVec = WireDefault(s2_alignedInstrVec)

  private val s2_blockSel          = VecInit(s2_alignedInstrVec.map(_.blockSel))
  private val s2_endOffsetVec      = VecInit(s2_alignedInstrVec.map(_.endOffset))
  private val s2_isCrossBlockInstr = VecInit(s2_alignedInstrVec.map(_.isCrossBlockInstr))
  dontTouch(s2_blockSel)

  private val s2_useUncacheFetch = RegEnable(Mux(tcFastS15Fire, false.B, s1_useUncacheFetch), false.B, s1_fire || tcFastS15Fire)
  private val s2_uncacheCanGo =
    (uncacheUnit.io.resp.valid && !uncacheUnit.io.resp.bits.needResend) || !s2_useUncacheFetch
  private val s2_uncacheCrossPageMask = s2_valid && uncacheUnit.io.resp.valid && uncacheUnit.io.resp.bits.needResend
  private val s2_toIBufferValid =
    s2_valid && (!s2_useUncacheFetch || (s2_uncacheCanGo && s2_useUncacheFetch)) && !s2_flush

  /* ** unache state handle ** */
  private val uncacheBusy = RegInit(false.B)
  // For uncache cross-page instr, the real PC is in the prev fetch block.
  private val uncachePc = RegInit(0.U.asTypeOf(GuardedPc()))
  // Uncache cross-page may hit seq fetch or mispred, check required.
  private val uncacheResendCheck = RegInit(false.B)
  when(s2_flush) {
    uncacheBusy := false.B
    uncachePc   := 0.U.asTypeOf(GuardedPc())
  }.elsewhen(uncacheUnit.io.req.fire) {
    uncacheBusy := true.B
    uncachePc := Mux(
      s2_prevEndIsHalfRviInfo.valid,
      s2_prevEndIsHalfRviInfo.bits.pc,
      s2_alignedInstrPcVec(s2_alignShiftNum)
    )
  }.elsewhen(uncacheUnit.io.resp.valid) {
    uncacheBusy := false.B
    // uncachePc := uncachePc
  }

  private val isFirstInstr = RegInit(true.B)
  when(isFirstInstr && io.toIBuffer.fire) {
    isFirstInstr := false.B
  }

  uncacheUnit.io.req.valid       := s2_valid && s2_useUncacheFetch && !uncacheBusy
  uncacheUnit.io.req.bits.pbmt   := s2_icacheMeta(0).itlbPbmt
  uncacheUnit.io.req.bits.isMmio := s2_icacheMeta(0).pmpMmio
  uncacheUnit.io.req.bits.paddr  := s2_icacheMeta(0).pAddr
  uncacheUnit.io.flush           := s2_flush
  uncacheUnit.io.isFirstInstr    := isFirstInstr
  uncacheUnit.io.ifuStall        := !io.toIBuffer.ready
  uncacheUnit.io.emptyAfter      := io.backendEmpty && io.ibufferEmpty
  io.toUncache <> uncacheUnit.io.toUncache
  uncacheUnit.io.fromUncache <> io.fromUncache

  private val uncacheData      = uncacheUnit.io.resp.bits.uncacheData
  private val uncacheException = uncacheUnit.io.resp.bits.exception
  // not RVC, no exception, crossing page boundary
  private val uncacheNeedResend = uncacheUnit.io.resp.bits.needResend && uncacheUnit.io.resp.valid
  private val s2_uncacheData =
    Mux(s2_prevEndIsHalfRviInfo.valid, Cat(uncacheData(15, 0), s2_prevEndIsHalfRviInfo.bits.data), uncacheData)
  private val uncacheIsRvc = s2_uncacheData(1, 0) =/= "b11".U
  uncacheRvcExpander.io.in      := Mux(s2_useUncacheFetch, s2_uncacheData, 0.U)
  uncacheRvcExpander.io.fsIsOff := io.csrFsIsOff

  s2_valid := ValidHold(
    // infire: s1 -> s2 fire
    s1_fire && !s1_flush,
    // outfire: When an uncache cross-page occurs and it is not an exception,
    // this instruction fetch should end and prepare to receive the next fetch signal.
    (io.toIBuffer.fire && s2_valid) || s2_uncacheCrossPageMask,
    // On flush, waiting for uncache response is handled by the channel itself.
    s2_flush
  )

  s2_ready := (io.toIBuffer.ready && (s2_uncacheCanGo || !s2_useUncacheFetch || s2_tcFastValid)) ||
    (!s2_valid && !s2_tcFastValid)

  /* ** prediction result check ** */
  checkerIn.valid              := s2_valid
  checkerIn.bits.jumpOffsetVec := s2_alignedJumpOffsetVec
  checkerIn.bits.pdInfoVec     := s2_alignedPdInfoVec
  checkerIn.bits.instrPcVec    := s2_alignedInstrPcVec
  checkerIn.bits.instrVec      := s2_alignedInstrVec

  private val s2_fixedInstrValid = checkerOutStage1.fixedInstrValid.asUInt
  dontTouch(s2_fixedInstrValid)

  /* ** frontend Trigger  ** */
  frontendTrigger.io.pds := s2_alignedPdInfoVec
  frontendTrigger.io.pc := VecInit(
    s2_alignedInstrPcVec.map(_.unGuard)
  )
  frontendTrigger.io.data            := 0.U.asTypeOf(Vec(IBufferEnqueueWidth + 1, UInt(16.W)))
  frontendTrigger.io.frontendTrigger := io.frontendTrigger
  private val s2_alignTriggered = frontendTrigger.io.triggered

  /* ** Phase 2.5: 3.0 GHz Pipelined Front-of-ICache TC-512 Fast Path (F0 -> F1 TagCmp -> F1.5 RegHit -> F2 Align) ** */
  private val ifuColdEmpty = !s0_valid && !s1_valid && !s2_valid &&
    !s0_prevEndIsHalfRvi && !s1_prevEndHalfRviInfo.valid && !s2_prevEndIsHalfRviInfo.valid && !wbValidWire
  private val coldPipeEmpty = io.fromICache.mainPipeEmpty && ifuColdEmpty

  private val tcMissValidReg  = RegInit(false.B)
  private val tcMissFtqIdxReg = RegInit(0.U.asTypeOf(new FtqPtr))
  private val tcFastS1Valid   = RegInit(false.B)
  private val tcFastS1Req     = RegInit(0.U.asTypeOf(new FtqToIfuTcPeekEntry))
  private val tcFastS15Valid  = RegInit(false.B)
  private val tcFastS15Req    = RegInit(0.U.asTypeOf(new FtqToIfuTcPeekEntry))

  private val tcPeek0 = fromFtq.tcPeek.req(0)
  private val tcPeek1 = fromFtq.tcPeek.req(1)
  private val tcPeek2 = fromFtq.tcPeek.req(2)
  private def tcPeekEligible(r: FtqToIfuTcPeekEntry): Bool = {
    r.valid && !r.hasBackendException && !r.hasSatpFlush &&
      !fromFtq.flushFromBpu.shouldFlushByStage2(r.ftqIdx, true.B) &&
      !fromFtq.flushFromBpu.shouldFlushByStage3(r.ftqIdx, true.B)
  }

  private val tcFastHardFlush = backendRedirect || wbRedirect.valid || uncacheRedirect.valid || io.coherencyFlush || !coldPipeEmpty
  private val tcFastMode = enableTcTrueBypass && coldPipeEmpty &&
    !io.coherencyFlush && !backendRedirect && !wbRedirect.valid && !uncacheRedirect.valid

  // Bandwidth-aware yield: preserve 2-block/cycle Cold Path throughput whenever WayLookup + FTQ can do a 2-block short fetch.
  // Keep TC-512 Fast Path active on WayLookup-empty / redirect / miss recovery, single-block fetch, or large blocks (>= 16 halfwords).
  private val tcShouldYieldToTwoFetch =
    io.fromICache.wayLookupCanTwoFetch && fromFtq.tcPeek.rawTwoFetchValid && (tcPeek0.endOffset < 16.U)

  // Stage F1.5 (100% Pure-FF Hit/Count! Zero SRAM delay on FTQ consume, ICache hold, Data SRAM read, and IBuffer prevInstrCount)
  tcFastS15Flush := tcFastHardFlush ||
    fromFtq.flushFromBpu.shouldFlushByStage2(tcFastS15Req.ftqIdx, tcFastS15Valid) ||
    fromFtq.flushFromBpu.shouldFlushByStage3(tcFastS15Req.ftqIdx, tcFastS15Valid)

  private val tcFastS15MatchesHead = tcPeek0.valid && (tcFastS15Req.ftqIdx === tcPeek0.ftqIdx)
  private val tcFastS15Hit = tcFastS15Valid && !tcFastS15Flush && tcFastS15MatchesHead &&
    traceCache.io.s15_validOut && traceCache.io.s15_hitOut
  private val tcFastS15Miss = tcFastS15Valid && !tcFastS15Flush &&
    (!tcFastS15MatchesHead || !traceCache.io.s15_validOut || !traceCache.io.s15_hitOut)

  tcFastS15UopCnt := traceCache.io.s15_uopCntM1Out +& 1.U
  tcFastS15Fire   := tcFastS15Hit && s2_ready
  tcFastS15Hold   := tcFastS15Hit && !s2_ready

  // Stage F1 (Tag Compare ONLY -> registers into F1.5; flushed cleanly by pure-FF F1.5 miss/flush)
  tcFastS1Flush := tcFastHardFlush || tcFastS15Miss || tcFastS15Flush ||
    fromFtq.flushFromBpu.shouldFlushByStage2(tcFastS1Req.ftqIdx, tcFastS1Valid) ||
    fromFtq.flushFromBpu.shouldFlushByStage3(tcFastS1Req.ftqIdx, tcFastS1Valid)

  // Stage F0 (Pure-FF 0/1/2-ahead speculative probe -> sustained 1.00 block/cycle with zero SRAM-to-SRAM loop)
  private val tcFastInFlightCnt   = tcFastS1Valid.asUInt +& tcFastS15Valid.asUInt
  private val tcFastS0MissBlocked = (tcFastInFlightCnt === 0.U) && tcMissValidReg && (tcPeek0.ftqIdx === tcMissFtqIdxReg)
  private val tcFastS0Blocked     = tcFastS0MissBlocked || tcFastS15Hold || tcFastS15Miss || tcFastS15Flush || tcShouldYieldToTwoFetch
  tcFastS0Req := MuxLookup(tcFastInFlightCnt, tcPeek0)(Seq(
    0.U -> tcPeek0,
    1.U -> tcPeek1,
    2.U -> tcPeek2
  ))
  tcFastS0Fire   := tcFastMode && tcPeekEligible(tcFastS0Req) && !tcFastS0Blocked
  tcFastS0Squash := false.B

  // 3.0 GHz STA: Pure-FF / SRAM-free ICacheMainPipe hold! Drops on the exact cycle F1.5 detects a miss (zero extra bubble).
  io.fromICache.tcFastHoldMainPipe := tcFastS0Fire || tcFastS1Valid || (tcFastS15Valid && !tcFastS15Miss)

  when(tcFastHardFlush || tcFastS15Miss || tcFastS15Flush) {
    tcFastS1Valid := false.B
  }.elsewhen(tcFastS15Hold) {
    tcFastS1Valid := tcFastS1Valid
  }.elsewhen(tcFastS0Fire) {
    tcFastS1Valid := true.B
    tcFastS1Req   := tcFastS0Req
  }.otherwise {
    tcFastS1Valid := false.B
  }

  when(tcFastHardFlush || tcFastS15Flush || tcFastS15Miss) {
    tcFastS15Valid := false.B
  }.elsewhen(tcFastS15Hold) {
    tcFastS15Valid := true.B
  }.elsewhen(tcFastS1Valid && !tcFastS1Flush) {
    tcFastS15Valid := true.B
    tcFastS15Req   := tcFastS1Req
  }.otherwise {
    tcFastS15Valid := false.B
  }

  when(backendRedirect || wbRedirect.valid || uncacheRedirect.valid || !coldPipeEmpty) {
    tcMissValidReg := false.B
  }.elsewhen(tcFastS15Miss) {
    tcMissValidReg  := true.B
    tcMissFtqIdxReg := tcFastS15Req.ftqIdx
  }.elsewhen(tcPeek0.valid && (tcPeek0.ftqIdx =/= tcMissFtqIdxReg)) {
    tcMissValidReg := false.B
  }

  // S2 TC-512 Fast Path latch (only flushed by redirects that also reset/restore IBuffer enqPtr!)
  s2_tcFastFlush := backendRedirect || wbRedirect.valid || uncacheRedirect.valid
  s2_tcFastValid := ValidHold(tcFastS15Fire, io.toIBuffer.fire && s2_tcFastValid, s2_tcFastFlush)
  private val s2_tcFastReq    = RegEnable(tcFastS15Req, tcFastS15Fire)
  private val s2_tcFastCntReg = RegEnable(tcFastS15UopCnt, tcFastS15Fire)
  s2_tcFastUopCnt := s2_tcFastCntReg
  private val s2_tcFastToIBufValid = s2_tcFastValid && !s2_tcFastFlush

  // Pre-align TC-512 Fast Path S2 outputs directly for IBuffer & BPU SPE
  private val s2_tcFastUopMask = Mux(
    s2_tcFastUopCnt(log2Ceil(FetchBlockInstNum)),
    Fill(FetchBlockInstNum, true.B),
    UIntToMask(s2_tcFastUopCnt(log2Ceil(FetchBlockInstNum) - 1, 0), FetchBlockInstNum)
  )
  private val s2_tcFastAlignedValid  = (s2_tcFastUopMask << s2_alignShiftNum).pad(IBufferEnqueueWidth)
  private val s2_tcFastAlignedInstrs = align(traceCache.io.s2_uops, s2_alignShiftNum)
  private val s2_tcFastAlignedIsRvc  = align(VecInit(traceCache.io.s2_isRvcMask.asBools), s2_alignShiftNum)
  private val s2_tcFastAlignedEndOff = align(traceCache.io.s2_endOffsets, s2_alignShiftNum)
  private val s2_tcFastAlignedBrAttr = align(traceCache.io.s2_brAttrs, s2_alignShiftNum)
  private val s2_tcFastLastLaneIdx   = s2_alignShiftNum +& s2_tcFastUopCnt - 1.U
  private val s2_tcFastAlignedPc = VecInit((0 until IBufferEnqueueWidth).map { i =>
    val startOff = Mux(s2_tcFastAlignedIsRvc(i), s2_tcFastAlignedEndOff(i), s2_tcFastAlignedEndOff(i) - 1.U)
    (s2_tcFastReq.startVAddr + (startOff << 1).asUInt).unGuard
  })
  private val s2_tcFastAlignedFoldPc = VecInit(s2_tcFastAlignedPc.map(pc => XORFold(pc(VAddrBits - 1, 1), MemPredPCWidth)))
  private val s2_tcFastPredTaken = VecInit((0 until IBufferEnqueueWidth).map { i =>
    s2_tcFastReq.taken && (i.U === s2_tcFastLastLaneIdx)
  })
  private val s2_tcFastIsLastInFtq = VecInit((0 until IBufferEnqueueWidth).map { i =>
    if (i == IBufferEnqueueWidth - 1) s2_tcFastAlignedValid(i)
    else s2_tcFastAlignedValid(i) && !s2_tcFastAlignedValid(i + 1)
  })

  XSError(s2_valid && s2_tcFastValid, "IFU: Cold S2 and TC-512 Fast Path S2 must be mutually exclusive!")

  XSPerfAccumulate("tc_fast_probe", tcFastS0Fire)
  XSPerfAccumulate("tc_fast_hit_consume", tcFastS15Fire)
  XSPerfAccumulate("tc_fast_miss", tcFastS15Miss)
  XSPerfAccumulate("tc_fast_to_ibuffer", io.toIBuffer.fire && s2_tcFastValid)
  XSPerfAccumulate("tc_fast_yield_two_fetch", tcFastMode && tcShouldYieldToTwoFetch)

  /* ** Wangjie Rev 4.0 TC-512 Decoded Trace Cache Hot-Path Bypass, Self-Check & Cold TFB Commit ** */
  traceCache.io.fastMode     := tcFastS0Fire || tcFastS1Valid || tcFastS15Valid
  traceCache.io.fastS15Fire  := tcFastS15Fire
  traceCache.io.fastS15Hold  := tcFastS15Hold
  traceCache.io.fastS15Flush := tcFastS15Flush || tcFastS15Miss
  traceCache.io.s1_fire      := s1_fire
  traceCache.io.s1_hold      := tcFastS15Hold
  traceCache.io.s1_flush     := Mux(tcFastS1Valid, tcFastS1Flush, s1_flush)
  traceCache.io.s2_fire      := s2_fire
  traceCache.io.s2_flush     := Mux(s2_tcFastValid, s2_tcFastFlush, s2_flush)

  private val s2_rvcIll           = VecInit(rvcExpanders.map(_.io.ill))
  private val s2_rvcExceptionMask = s2_fixedInstrValid & s2_rvcIll.asUInt

  private val s2_hasPredecFault = VecInit((0 until IBufferEnqueueWidth).map { i =>
    val v     = s2_alignedInstrValid(i)
    val pd    = s2_alignedPdInfoVec(i)
    val instr = s2_alignedInstrVec(i)
    v && (
      ((pd.brAttribute.isDirect || pd.brAttribute.isIndirect) && !instr.isPredTaken) ||
        (pd.notCFI && instr.isPredTaken) ||
        instr.invalidTaken
    )
  }).asUInt.orR
  private val s2_hasTrigger = VecInit(s2_alignTriggered.map(_ =/= TriggerAction.None)).asUInt.orR

  private val s2_tcCleanBlock =
    s2_firstValid && !s2_secondValid &&
      !s2_useUncacheFetch &&
      !s2_prevEndIsHalfRviInfo.valid &&
      !s2_firstEndHalfRvi.valid &&
      !s2_icacheMeta(0).exception.hasException &&
      !s2_icacheMeta(0).isBackendException &&
      !s2_icacheMeta(0).hasSatpFlush &&
      !s2_rvcExceptionMask.orR &&
      !s2_hasPredecFault &&
      !s2_hasTrigger

  private val s2_tcBypassActive = s2_valid && !s2_tcFastValid && traceCache.io.s2_hit && s2_tcCleanBlock
  private val s2_tcAlignedUops  = align(traceCache.io.s2_uops, s2_alignShiftNum)

  private val s2_finalExpandedInstrDataVec = VecInit((0 until IBufferEnqueueWidth).map { i =>
    Mux(s2_tcBypassActive && s2_fixedInstrValid(i), s2_tcAlignedUops(i), s2_expandedInstrDataVec(i))
  })
  s2_expandedInstrVec.zip(s2_finalExpandedInstrDataVec).foreach { case (instr, expandedData) =>
    instr.data := expandedData
  }

  // Hardware bit-exact cycle-by-cycle verification between TC-512 hot uops and cold RVC expanders
  private val s2_tcUopMismatch = VecInit((0 until IBufferEnqueueWidth).map { i =>
    s2_fixedInstrValid(i) && (s2_tcAlignedUops(i) =/= s2_expandedInstrDataVec(i))
  }).asUInt.orR
  XSError(
    s2_fire && s2_tcBypassActive && (((traceCache.io.s2_uopCntM1 +& 1.U) =/= s2_instrCount) || s2_tcUopMismatch),
    "SemantageTraceCache hot-path uop mismatch against cold RVC expander!"
  )

  private val s2_unshiftedColdUops = VecInit((0 until 32).map { k =>
    MuxLookup(s2_alignShiftNum, s2_expandedInstrDataVec(k))(Seq(
      0.U -> s2_expandedInstrDataVec(k),
      1.U -> s2_expandedInstrDataVec(k + 1),
      2.U -> s2_expandedInstrDataVec(k + 2),
      3.U -> s2_expandedInstrDataVec(k + 3)
    ))
  })
  private val s2_blockHasBranch = VecInit((0 until IBufferEnqueueWidth).map { i =>
    s2_fixedInstrValid(i) && !s2_alignedPdInfoVec(i).notCFI
  }).asUInt.orR
  private val s2_blockHasCall = VecInit((0 until IBufferEnqueueWidth).map { i =>
    s2_fixedInstrValid(i) && s2_alignedPdInfoVec(i).brAttribute.hasPush && !s2_alignedPdInfoVec(i).brAttribute.hasPop
  }).asUInt.orR
  private val s2_blockHasRet = VecInit((0 until IBufferEnqueueWidth).map { i =>
    s2_fixedInstrValid(i) && s2_alignedPdInfoVec(i).brAttribute.hasPop && !s2_alignedPdInfoVec(i).brAttribute.hasPush
  }).asUInt.orR
  private val (s2_speSltMask, s2_speLoadMask) = {
    var sltM  = 0.U(32.W)
    var loadM = 0.U(32.W)
    for (i <- 0 until IBufferEnqueueWidth) {
      val v       = s2_fixedInstrValid(i)
      val inst    = s2_expandedInstrDataVec(i)
      val op      = inst(6, 0)
      val rd      = inst(11, 7)
      val f3      = inst(14, 12)
      val isLoad  = op === "b0000011".U
      val isOpImm = op === "b0010011".U || op === "b0011011".U
      val isOpReg = op === "b0110011".U || op === "b0111011".U
      val isLui   = op === "b0110111".U || op === "b0010111".U
      val isJ     = op === "b1101111".U || op === "b1100111".U
      val wrRd    = v && (rd =/= 0.U) && (isLoad || isOpImm || isOpReg || isLui || isJ)
      val isSlt   = (op === "b0010011".U || op === "b0110011".U) && (f3 === "b010".U || f3 === "b011".U)
      val rdOH    = Mux(wrRd, UIntToOH(rd, 32), 0.U(32.W))
      loadM = (loadM & (~rdOH).asUInt) | Mux(wrRd && isLoad, rdOH, 0.U(32.W))
      sltM  = (sltM & (~rdOH).asUInt) | Mux(wrRd && isSlt, rdOH, 0.U(32.W))
    }
    (sltM, loadM)
  }

  private val s2_unshiftedIsRvcMask = VecInit((0 until 32).map { k =>
    MuxLookup(s2_alignShiftNum, s2_expandedInstrVec(k).isRvc)(Seq(
      0.U -> s2_expandedInstrVec(k).isRvc,
      1.U -> s2_expandedInstrVec(k + 1).isRvc,
      2.U -> s2_expandedInstrVec(k + 2).isRvc,
      3.U -> s2_expandedInstrVec(k + 3).isRvc
    ))
  }).asUInt
  private val s2_unshiftedEndOffsets = VecInit((0 until 32).map { k =>
    MuxLookup(s2_alignShiftNum, s2_endOffsetVec(k))(Seq(
      0.U -> s2_endOffsetVec(k),
      1.U -> s2_endOffsetVec(k + 1),
      2.U -> s2_endOffsetVec(k + 2),
      3.U -> s2_endOffsetVec(k + 3)
    ))
  })
  private val s2_unshiftedBrAttrs = VecInit((0 until 32).map { k =>
    MuxLookup(s2_alignShiftNum, s2_alignedPdInfoVec(k).brAttribute)(Seq(
      0.U -> s2_alignedPdInfoVec(k).brAttribute,
      1.U -> s2_alignedPdInfoVec(k + 1).brAttribute,
      2.U -> s2_alignedPdInfoVec(k + 2).brAttribute,
      3.U -> s2_alignedPdInfoVec(k + 3).brAttribute
    ))
  })

  traceCache.io.fillValid      := s2_fire && s2_valid && !s2_flush && !s2_tcFastValid && s2_tcCleanBlock && !s2_tcBypassActive
  traceCache.io.fillStartPc    := s2_fetchBlock(0).startVAddr.unGuard
  traceCache.io.fillEndOffset  := s2_fetchBlock(0).takenCfiOffset.bits
  traceCache.io.fillTaken      := s2_fetchBlock(0).takenCfiOffset.valid
  traceCache.io.fillFsIsOff    := io.csrFsIsOff
  traceCache.io.fillUopCnt     := s2_instrCount.pad(6)
  traceCache.io.fillHasBranch  := s2_blockHasBranch
  traceCache.io.fillUops       := s2_unshiftedColdUops
  traceCache.io.fillIsRvcMask  := s2_unshiftedIsRvcMask
  traceCache.io.fillEndOffsets := s2_unshiftedEndOffsets
  traceCache.io.fillBrAttrs    := s2_unshiftedBrAttrs
  traceCache.io.fillSpeSummary := Cat(s2_speSltMask, s2_speLoadMask, s2_blockHasCall, s2_blockHasRet)

  toFtq.tcFeedback.respValid     := (s2_fire && s2_valid && !s2_flush && traceCache.io.s2_respValid && s2_tcCleanBlock) ||
    (s2_fire && s2_tcFastValid && !s2_tcFastFlush)
  toFtq.tcFeedback.hit           := s2_tcFastValid || s2_tcBypassActive
  toFtq.tcFeedback.grantPf       := traceCache.io.s1_grantPf
  toFtq.tcFeedback.tcFastConsume := tcFastS15Fire

  /* ** send to IBuffer (Phase 2: unified Cold S2 + TC-512 Fast Path S2, zero IBuffer changes) ** */
  io.toIBuffer.valid          := s2_toIBufferValid || s2_tcFastToIBufValid
  io.toIBuffer.bits.instrs    := Mux(s2_tcFastValid, s2_tcFastAlignedInstrs, s2_finalExpandedInstrDataVec)
  io.toIBuffer.bits.valid     := Mux(s2_tcFastValid, s2_tcFastAlignedValid, s2_alignedInstrValid)
  io.toIBuffer.bits.enqEnable := Mux(s2_tcFastValid, s2_tcFastAlignedValid, s2_fixedInstrValid)
  io.toIBuffer.bits.isRvc     := Mux(s2_tcFastValid, s2_tcFastAlignedIsRvc, VecInit(s2_expandedInstrVec.map(_.isRvc)))
  io.toIBuffer.bits.pc := Mux(
    s2_tcFastValid,
    s2_tcFastAlignedPc,
    VecInit(s2_alignedInstrPcVec.map(_.unGuard))
  ) // for debug
  io.toIBuffer.bits.prevIBufEnqPtr := s2_prevIBufEnqPtr
  io.toIBuffer.bits.ftqPtr.zipWithIndex.foreach { case (ftqPtr, i) =>
    ftqPtr := Mux(
      s2_tcFastValid,
      s2_tcFastReq.ftqIdx,
      Mux(s2_blockSel(i) || s2_isCrossBlockInstr(i), s2_fetchBlock(1).ftqIdx, s2_fetchBlock(0).ftqIdx)
    )
  }

  /* in s2, prevInstrCount equals to next cycle's IBuffer.numFromFetch without predChecker. "prev" means s1,
   * when s1 fire (s1_valid && s2_ready), use s1_specInstrCount; when tcFastS15Fire, use tcFastS15UopCnt;
   * else when s2 stall (s2_valid && !s2_ready), use s2_instrCount (or s2_tcFastUopCnt for TC-512 Fast Path).
   */
  io.toIBuffer.bits.prevInstrCount := MuxCase(
    Mux(s2_useUncacheFetch, 1.U, s2_instrCount),
    Seq(
      tcFastS15Fire  -> tcFastS15UopCnt,
      s1_fire        -> Mux(s1_useUncacheFetch, 1.U, s1_specInstrCount),
      s2_tcFastValid -> s2_tcFastUopCnt
    )
  )

  // Find the last entry based on the boundaries of compacted valid signals.
  private val select = VecInit(s2_blockSel.zip(s2_isCrossBlockInstr).map {
    case (blockSel, isCrossBlock) => blockSel || isCrossBlock
  })
  private val enq = io.toIBuffer.bits.enqEnable

  private val s2_firstHasRvcIll   = ((~select.asUInt).asUInt & s2_rvcExceptionMask).orR
  private val s2_rvcException     = ExceptionType.fromRvcExpander(s2_rvcExceptionMask.orR, s2_valid)

  private val s2_icacheExceptionMask = UIntToOH(s2_icacheExceptionIdx, IBufferEnqueueWidth)

  io.toIBuffer.bits.isLastInFtqEntry := VecInit((0 until IBufferEnqueueWidth).map { i =>
    val coldLast =
      if (i == IBufferEnqueueWidth - 1) enq(i)
      else enq(i) ^ ((select(i) === select(i + 1)) & enq(i + 1))
    Mux(s2_tcFastValid, s2_tcFastIsLastInFtq(i), coldLast)
  })
  io.toIBuffer.bits.instrEndOffset.zipWithIndex.foreach { case (a, i) =>
    a.predTaken := Mux(s2_tcFastValid, s2_tcFastPredTaken(i), s2_expandedInstrVec(i).isPredTaken && !s2_useUncacheFetch)
    a.offset    := Mux(s2_tcFastValid, s2_tcFastAlignedEndOff(i), s2_endOffsetVec(i))
  }
  io.toIBuffer.bits.foldpc := Mux(s2_tcFastValid, s2_tcFastAlignedFoldPc, s2_alignedFoldPc)
  // mark the exception only on first instruction
  io.toIBuffer.bits.exceptionType := Mux(
    s2_tcFastValid,
    ExceptionType.None,
    MuxCase(
      s2_rvcException,
      Seq(
        s2_icacheMeta(0).exception.hasException -> s2_icacheMeta(0).exception,
        s2_firstHasRvcIll                       -> s2_rvcException,
        s2_icacheMeta(1).exception.hasException -> s2_icacheMeta(1).exception
      )
    )
  )
  // backendException only needs to be set for the first instruction.
  // Other instructions in the same block may have pf or af set,
  // which is a side effect of the first instruction and actually not necessary.
  io.toIBuffer.bits.isBackendException := Mux(s2_tcFastValid, false.B, s2_icacheMeta(0).isBackendException)
  io.toIBuffer.bits.hasSatpFlush       := Mux(s2_tcFastValid, false.B, s2_icacheMeta(0).hasSatpFlush)
  // if we have a rvi crossing page, with previous half normal and latter half has exception,
  // we need to tell backend to calculate the correct xepc
  io.toIBuffer.bits.exceptionCrossPage := Mux(
    s2_tcFastValid,
    false.B,
    // if first block has exception and has a half rvi (implies that previous request does not have exception),
    s2_icacheMeta(0).exception.hasException && s2_prevEndIsHalfRviInfo.valid ||
      // or, the second block has exception while the first block does not, and the first block ends with a half rvi
      !s2_icacheMeta(0).exception.hasException && s2_icacheMeta(1).exception.hasException && s2_firstEndHalfRvi.valid
  )
  // if any fetch block has an exception found by icache, use exceptionIdx calculated in s1, otherwise use rvcExpander
  io.toIBuffer.bits.exceptionMask := Mux(
    s2_tcFastValid,
    0.U(IBufferEnqueueWidth.W),
    MuxCase(
      s2_rvcExceptionMask,
      Seq(
        s2_icacheMeta(0).exception.hasException -> s2_icacheExceptionMask,
        s2_firstHasRvcIll                       -> s2_rvcExceptionMask,
        s2_icacheMeta(1).exception.hasException -> s2_icacheExceptionMask
      )
    )
  )

  io.toIBuffer.bits.triggered := Mux(
    s2_tcFastValid,
    VecInit.fill(IBufferEnqueueWidth)(TriggerAction.None),
    s2_alignTriggered
  )

  val enqVec = io.toIBuffer.bits.enqEnable
  val allocateSeqNum = VecInit((0 until IBufferEnqueueWidth).map { i =>
    val idx  = PopCount(enqVec.take(i + 1))
    val pc   = io.toIBuffer.bits.pc(i).toUInt
    val code = io.toIBuffer.bits.instrs(i)
    val seq  = PerfCCT.createInstMetaAtFetch(idx, pc, code, s2_fire & enqVec(i), clock, reset)
    val res  = WireDefault(0.U.asTypeOf(new InstSeqNum))
    res.seqNum := seq
    // leave uopIdx to 0.U
    res
  })
  io.toIBuffer.bits.debug_seqNum.zipWithIndex.foreach { case (seqNum, i) =>
    seqNum := Mux(s2_fire, allocateSeqNum(i), 0.U.asTypeOf(new InstSeqNum))
  }

  /** to backend */
  // s4_gpAddr is valid iff gpf is detected.
  // Uncache doesn’t request iTLB; it only returns bus exceptions.
  private val s2_toGpaMemCandidates = (s2_fetchBlock zip s2_icacheMeta).map { case (fb, meta) =>
    val candidate = Wire(new IfuToGpAddrMem)
    candidate.wen                     := s2_toIBufferValid && meta.exception.isGpf
    candidate.waddr                   := fb.ftqIdx.value
    candidate.wdata.gpaddr            := meta.gpAddr.toUInt
    candidate.wdata.isForVSnonLeafPTE := meta.isForVSnonLeafPTE
    candidate
  }

  io.toBackend.gpAddrMem := PriorityMux(s2_toGpaMemCandidates.map(candidate => candidate.wen -> candidate))

  // Write back to Ftq
  private val s2_uncacheRange     = VecInit((0 until FetchBlockInstNum).map(i => if (i == 0) true.B else false.B))
  private val uncacheFlushWb      = Wire(Valid(new FrontendRedirect))
  private val uncachePd           = 0.U.asTypeOf(Vec(FetchBlockInstNum, new PreDecodeInfo))
  private val uncacheMisEndOffset = Wire(Valid(UInt(FetchBlockInstOffsetWidth.W)))

  uncacheMisEndOffset.valid := s2_useUncacheFetch
  uncacheMisEndOffset.bits  := Mux(uncacheIsRvc || s2_prevEndIsHalfRviInfo.valid || uncacheNeedResend, 0.U, 1.U)

  // Send mmioFlushWb back to FTQ 1 cycle after uncache fetch return
  // When backend redirect, mmioState reset after 1 cycle.
  // In this case, mask .valid to avoid overriding backend redirect
  private val uncacheTarget =
    Mux(
      uncacheIsRvc || s2_prevEndIsHalfRviInfo.valid || uncacheNeedResend,
      s2_fetchBlock(0).startVAddr + 2.U,
      s2_fetchBlock(0).startVAddr + 4.U
    )
  // Due to the presence of uncache requests, s2_valid && io.toIBuffer.ready is not equivalent to s2_fire.
  uncacheFlushWb.valid :=
    s2_valid && io.toIBuffer.ready && s2_useUncacheFetch && !backendRedirect && (s2_uncacheCanGo || uncacheNeedResend)
  uncacheFlushWb.bits.canTrain  := false.B
  uncacheFlushWb.bits.ftqIdx    := s2_fetchBlock(0).ftqIdx
  uncacheFlushWb.bits.pc        := s2_fetchBlock(0).startVAddr.toUInt
  uncacheFlushWb.bits.taken     := false.B
  uncacheFlushWb.bits.ftqOffset := uncacheMisEndOffset.bits
  uncacheFlushWb.bits.isRVC     := uncacheIsRvc
  uncacheFlushWb.bits.attribute := BranchAttribute.None
  uncacheFlushWb.bits.target    := uncacheTarget.toUInt

  when(s2_valid && s2_useUncacheFetch) {
    val inst        = s2_uncacheData
    val brAttribute = BranchAttribute.decode(inst)

    val uncacheRvcException = ExceptionType.fromRvcExpander(uncacheRvcExpander.io.ill)
    io.toIBuffer.bits.instrs(s2_alignShiftNum) := Mux(
      uncacheRvcExpander.io.ill,
      uncacheRvcExpander.io.in,
      uncacheRvcExpander.io.out.bits
    )

    io.toIBuffer.bits.pc(s2_alignShiftNum)    := uncachePc.unGuard
    io.toIBuffer.bits.isRvc(s2_alignShiftNum) := uncacheIsRvc
    io.toIBuffer.bits.instrEndOffset(s2_alignShiftNum).offset := Mux(
      uncacheIsRvc || s2_prevEndIsHalfRviInfo.valid,
      0.U,
      1.U
    )

    io.toIBuffer.bits.exceptionType := s2_icacheMeta(0).exception || uncacheException || uncacheRvcException
    // execption can happen in next page only when cross page.
    io.toIBuffer.bits.exceptionCrossPage :=
      s2_prevEndIsHalfRviInfo.valid && (s2_icacheMeta(0).exception.hasException || uncacheException.hasException)
    io.toIBuffer.bits.exceptionMask := UIntToOH(s2_alignShiftNum, IBufferEnqueueWidth)

    // In uncache scenarios, only a single instruction is allowed for execution,
    // so the valid signal enqueued into the IBuffer must be aligned.
    io.toIBuffer.bits.valid     := Cat(0.U(FetchBlockInstNum.W), UIntToOH(s2_alignShiftNum))
    io.toIBuffer.bits.enqEnable := Cat(0.U(FetchBlockInstNum.W), UIntToOH(s2_alignShiftNum))

    uncacheFlushWb.bits.isRVC     := uncacheIsRvc
    uncacheFlushWb.bits.attribute := brAttribute
  }

  // Core change: Route cross-page uncache data to S1 for unified management.
  // S2 can now directly concatenate uncache instructions using s2_prevLastIsHalfRvi during fetch.
  // This fixes the edge case where instructions spanning both cache and uncache channels fell through
  // the cracks of the existing S1 (cache) and S2 (uncache) cross-page handling logic.
  uncacheRedirect.valid := s2_valid && io.toIBuffer.ready && s2_useUncacheFetch && (s2_uncacheCanGo || uncacheNeedResend)
  uncacheRedirect.instrCount            := Mux(uncacheNeedResend, 0.U, 1.U)
  uncacheRedirect.prevIBufEnqPtr        := s2_prevIBufEnqPtr
  uncacheRedirect.halfRviInfo.valid     := uncacheNeedResend
  uncacheRedirect.halfRviInfo.bits.pc   := uncachePc
  uncacheRedirect.halfRviInfo.bits.data := uncacheData(15, 0)

  // Wangjie SEMANTAGE Rev 4.0 + Phase 2 Dual-Source Stage-2 Stream (Hot TC-512 66b SPE Sideband + Expanded Lanes) -> BPU SPE
  io.toBpuSpe.fire          := s2_fire && (s2_tcFastValid || !s2_useUncacheFetch)
  io.toBpuSpe.tcHit         := s2_tcFastValid || s2_tcBypassActive
  io.toBpuSpe.tcSpe         := traceCache.io.s2_speSummary
  io.toBpuSpe.tcSpe.valid   := (s2_tcFastValid || s2_tcBypassActive) && traceCache.io.s2_speSummary.valid
  io.toBpuSpe.blockStart    := VecInit((0 until FetchPorts).map { i =>
    if (i == 0) Mux(s2_tcFastValid, s2_tcFastReq.startVAddr.unGuard, s2_fetchBlock(0).startVAddr.unGuard)
    else s2_fetchBlock(1).startVAddr.unGuard
  })
  io.toBpuSpe.blockValid    := VecInit((0 until FetchPorts).map { i =>
    if (i == 0) Mux(s2_tcFastValid, true.B, s2_firstValid)
    else Mux(s2_tcFastValid, false.B, s2_secondValid)
  })
  for (i <- 0 until IBufferEnqueueWidth) {
    val laneEn = io.toIBuffer.bits.enqEnable(i) && io.toIBuffer.bits.valid(i) && (s2_tcFastValid || !s2_useUncacheFetch)
    io.toBpuSpe.lanes(i).valid       := laneEn
    io.toBpuSpe.lanes(i).pc          := io.toIBuffer.bits.pc(i)
    io.toBpuSpe.lanes(i).instr       := io.toIBuffer.bits.instrs(i)
    io.toBpuSpe.lanes(i).ftqPtr      := io.toIBuffer.bits.ftqPtr(i)
    io.toBpuSpe.lanes(i).isLastInFtq := io.toIBuffer.bits.isLastInFtqEntry(i)
    io.toBpuSpe.lanes(i).attribute   := Mux(s2_tcFastValid, s2_tcFastAlignedBrAttr(i), s2_alignedPdInfoVec(i).brAttribute)
    io.toBpuSpe.lanes(i).predTaken   := io.toIBuffer.bits.instrEndOffset(i).predTaken
  }
  /* *****************************************************************************
   * IFU Write-back Stage
   * - write back preDecode information to Ftq to update
   * - redirect if found fault prediction
   * - redirect if false hit last half(last PC is not start + 32 Bytes, but in the middle of an notCFI RVI instruction)
   * ***************************************************************************** */
  private val wbEnable          = RegNext(s1_fire && !s1_flush) && !s2_useUncacheFetch && !s2_flush
  private val wbValid           = RegNext(wbEnable, init = false.B)
  wbValidWire := wbValid
  private val wbFirstValid      = RegEnable(s2_firstValid, wbEnable)
  private val wbSecondValid     = RegEnable(s2_secondValid, wbEnable)
  private val wbAlignFetchBlock = RegEnable(s2_fetchBlock, wbEnable)
  private val wbPrevIBufEnqPtr  = RegEnable(s2_prevIBufEnqPtr, wbEnable)
  private val wbInstrCount      = RegEnable(PopCount(io.toIBuffer.bits.enqEnable), wbEnable)

  private val wbFirstEndHalfRvi = RegEnable(s2_firstEndHalfRvi, wbEnable)
  private val wbTotalEndHalfRvi = RegEnable(s2_totalEndHalfRvi, wbEnable)

  s2_wbNotFlush := wbAlignFetchBlock(0).ftqIdx === s2_fetchBlock(0).ftqIdx && s2_valid && wbValid

  private val checkerRedirect = checkerOutStage2.checkerRedirect
  private val checkFlushWb = {
    val b         = Wire(Valid(new FrontendRedirect))
    val ftqIdx    = VecInit(wbAlignFetchBlock.map(_.ftqIdx))
    val startAddr = VecInit(wbAlignFetchBlock.map(_.startVAddr.toUInt))
    val select    = checkerRedirect.bits.blockSel || checkerRedirect.bits.isCrossBlockInstr
    val attribute = checkerRedirect.bits.attribute
    val canTrain = attribute.isDirect || attribute.isReturn ||
      checkerRedirect.bits.invalidTaken || checkerRedirect.bits.notCfiTaken
    b.valid          := wbValid && checkerRedirect.valid
    b.bits.canTrain  := canTrain
    b.bits.ftqIdx    := Mux(select, ftqIdx(1), ftqIdx(0))
    b.bits.pc        := Mux(select, startAddr(1), startAddr(0))
    b.bits.taken     := checkerRedirect.bits.taken
    b.bits.ftqOffset := checkerRedirect.bits.endOffset
    b.bits.isRVC     := checkerRedirect.bits.isRVC
    b.bits.attribute := checkerRedirect.bits.attribute
    b.bits.target    := checkerRedirect.bits.target.toUInt
    b
  }

  toFtq.wbRedirect := Mux(wbValid, checkFlushWb, uncacheFlushWb)

  private val wbSelectedEndHalfRvi = Mux(
    !checkerRedirect.bits.blockSel,
    wbFirstEndHalfRvi,
    wbTotalEndHalfRvi
  )

  wbRedirect.valid             := checkFlushWb.valid
  wbRedirect.instrCount        := wbInstrCount
  wbRedirect.prevIBufEnqPtr    := wbPrevIBufEnqPtr
  wbRedirect.halfRviInfo       := wbSelectedEndHalfRvi
  wbRedirect.halfRviInfo.valid := wbSelectedEndHalfRvi.valid && checkerRedirect.bits.invalidTaken

  private val s1_icachePerfInfo = RegEnable(io.fromICache.perf, s0_fire)
  private val s2_icachePerfInfo = RegEnable(s1_icachePerfInfo, s1_fire)

  val perfEvents: Seq[(String, Bool)] = Seq(
    ("frontendFlush                ", wbRedirect.valid),
    ("ifu_req                      ", io.toIBuffer.fire),
    ("ifu_miss                     ", io.toIBuffer.fire && !s2_icachePerfInfo.hit),
    ("ifu_req_cacheline_0          ", io.toIBuffer.fire),
    ("ifu_req_cacheline_1          ", io.toIBuffer.fire && s2_icachePerfInfo.isDoubleLine),
    ("ifu_req_cacheline_0_hit      ", io.toIBuffer.fire && s2_icachePerfInfo.hit0),
    ("ifu_req_cacheline_1_hit      ", io.toIBuffer.fire && s2_icachePerfInfo.hit1),
    ("only_0_hit                   ", io.toIBuffer.fire && s2_icachePerfInfo.hit0NoReq1),
    ("only_0_miss                  ", io.toIBuffer.fire && s2_icachePerfInfo.miss0NoReq1),
    ("hit_0_hit_1                  ", io.toIBuffer.fire && s2_icachePerfInfo.hit0Hit1),
    ("hit_0_miss_1                 ", io.toIBuffer.fire && s2_icachePerfInfo.hit0Miss1),
    ("miss_0_hit_1                 ", io.toIBuffer.fire && s2_icachePerfInfo.miss0Hit1),
    ("miss_0_miss_1                ", io.toIBuffer.fire && s2_icachePerfInfo.miss0Miss1)
  )
  generatePerfEvent()
  perfAnalyzer.io.ifuPerfCtrl.fromFtqBubble    := !io.fromICache.req.valid && io.fromICache.req.ready
  perfAnalyzer.io.ifuPerfCtrl.backendRedirect  := backendRedirect
  perfAnalyzer.io.ifuPerfCtrl.ifuWbRedirect    := wbRedirect.valid
  perfAnalyzer.io.ifuPerfCtrl.fromBpuFlush     := s0_flushFromBpu
  perfAnalyzer.io.ifuPerfCtrl.fromICacheBubble := false.B

  perfAnalyzer.io.topdownIn.icacheTopdown          := io.fromICache.topdown
  perfAnalyzer.io.topdownIn.ftqTopdown             := io.fromFtq.topdownInfo
  perfAnalyzer.io.topdownIn.backendRedirectTopdown := io.backendRedirectTopdown

  perfAnalyzer.io.perfInfo.icachePerfInfo                 := s2_icachePerfInfo
  perfAnalyzer.io.perfInfo.checkPerfInfo.valid(0)         := wbValid && wbFirstValid
  perfAnalyzer.io.perfInfo.checkPerfInfo.valid(1)         := wbValid && wbSecondValid
  perfAnalyzer.io.perfInfo.checkPerfInfo.perfFaultType(0) := checkerOutStage2.perfFaultType(0)
  perfAnalyzer.io.perfInfo.checkPerfInfo.perfFaultType(1) := checkerOutStage2.perfFaultType(1)
  perfAnalyzer.io.perfInfo.checkPerfInfo.startVAddr(0)    := wbAlignFetchBlock(0).startVAddr.toUInt
  perfAnalyzer.io.perfInfo.checkPerfInfo.startVAddr(1)    := wbAlignFetchBlock(1).startVAddr.toUInt
  perfAnalyzer.io.perfInfo.checkPerfInfo.taken(0)         := wbAlignFetchBlock(0).takenCfiOffset.valid
  perfAnalyzer.io.perfInfo.checkPerfInfo.taken(1)         := wbAlignFetchBlock(1).takenCfiOffset.valid
  perfAnalyzer.io.perfInfo.checkPerfInfo.misPred          := checkerRedirect.valid
  perfAnalyzer.io.perfInfo.checkPerfInfo.selectBlock      := checkerRedirect.bits.blockSel
  perfAnalyzer.io.perfInfo.checkPerfInfo.misEndOffset     := checkerRedirect.bits.endOffset
  perfAnalyzer.io.perfInfo.checkPerfInfo.uncacheBubble    := s2_useUncacheFetch && !s2_uncacheCanGo

  perfAnalyzer.io.perfInfo.toIBufferInfo.ibufferFire   := io.toIBuffer.fire
  perfAnalyzer.io.perfInfo.toIBufferInfo.enqEnable     := io.toIBuffer.bits.enqEnable & io.toIBuffer.bits.valid
  perfAnalyzer.io.perfInfo.toIBufferInfo.startVAddr(0) := Mux(s2_tcFastValid, s2_tcFastReq.startVAddr.toUInt, s2_fetchBlock(0).startVAddr.toUInt)
  perfAnalyzer.io.perfInfo.toIBufferInfo.startVAddr(1) := s2_fetchBlock(1).startVAddr.toUInt
  io.toIBuffer.bits.topdownInfo                        := perfAnalyzer.io.topdownOut.topdown

  XSPerfAccumulate("2fetch_to_ibuffer", io.toIBuffer.fire && s2_secondValid)
}
