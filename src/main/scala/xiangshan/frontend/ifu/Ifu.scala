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
import xiangshan.frontend.Pc
import xiangshan.frontend.PcInit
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
  private val traceCacheBanks    = Seq.fill(2)(Module(new SemantageTraceCache))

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

  // Phase 3.3: 3.0 GHz Pipelined Dual-Bank 2-Taken Cross-Branch TC-1K Fast Path (F0 -> F1 -> F1.5 -> F2)
  private val enableTcTrueBypass =
    (frontendParameters.bpuParameters.semantageParameters.EnableTraceCache &&
      frontendParameters.bpuParameters.semantageParameters.EnableTcTrueBypass).B
  // Phase 3.6: Restore pc(6) ^ pc(5) bank hash (64B/32B stride balance; pc(4) hurt cross-bank dual-probe -37%)
  private def tcBankOf(pc: UInt): Bool = pc(6) ^ pc(5)
  private val tcFastS0Fire0     = WireInit(false.B)
  private val tcFastS0Bank1Fire = WireInit(false.B)
  private val tcFastS0SamePcFire = WireInit(false.B)
  private val tcFastS0Fire1     = WireInit(false.B)
  private val tcFastS0Squash    = WireInit(false.B)
  private val tcFastS0Req0      = WireInit(0.U.asTypeOf(new FtqToIfuTcPeekEntry))
  private val tcFastS0Req1      = WireInit(0.U.asTypeOf(new FtqToIfuTcPeekEntry))
  private val tcFastS0Bank0     = WireInit(false.B)
  private val tcFastS0Bank1     = WireInit(false.B)
  private val tcFastS1Flush     = WireInit(false.B)
  private val tcFastS15Fire     = WireInit(false.B)
  private val tcFastS15DualFire = WireInit(false.B)
  private val tcFastS15Hold     = WireInit(false.B)
  private val tcFastS15Flush0   = WireInit(false.B)
  private val tcFastS15Flush1   = WireInit(false.B)
  private val tcFastS15UopCnt   = WireInit(0.U((log2Ceil(FetchBlockInstNum) + 1).W))
  private val s2_tcFastValid    = WireInit(false.B)
  private val s2_tcFastDual     = WireInit(false.B)
  private val s2_tcFastFlush    = WireInit(false.B)
  private val s2_tcFastUopCnt   = WireInit(0.U((log2Ceil(FetchBlockInstNum) + 1).W))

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

  // Phase 4 (Scheme A): 64-entry FTQ-indexed Macro-Block metadata + Cold-path segment tracker
  private val macroNumSegsMem = RegInit(VecInit.fill(FtqSize)(1.U(2.W)))
  private val macroHashMem    = RegInit(VecInit.fill(FtqSize)(0.U(8.W)))
  when(fromFtq.macroMetaWrite.valid) {
    macroNumSegsMem(fromFtq.macroMetaWrite.ftqIdx) := fromFtq.macroMetaWrite.numSegs
    macroHashMem(fromFtq.macroMetaWrite.ftqIdx)    := fromFtq.macroMetaWrite.macroHash
  }
  private val s0_prevColdValid  = RegInit(false.B)
  private val s0_prevColdFtqIdx = RegInit(0.U.asTypeOf(new FtqPtr))
  private val s0_prevColdSegId  = RegInit(0.U(2.W))
  private val s0_macroNumSegs   = macroNumSegsMem(s0_fetchBlock(0).ftqIdx.value)
  private val s0_macroHash      = macroHashMem(s0_fetchBlock(0).ftqIdx.value)
  private val s0_coldSegId = Mux(
    s0_prevColdValid && (s0_fetchBlock(0).ftqIdx === s0_prevColdFtqIdx) && (s0_macroNumSegs > 1.U),
    s0_prevColdSegId + 1.U,
    0.U(2.W)
  )
  private val s0_prevColdFlushedByBpu = fromFtq.flushFromBpu.shouldFlushByStage3(s0_prevColdFtqIdx, s0_prevColdValid) ||
    fromFtq.flushFromBpu.shouldFlushByStage2(s0_prevColdFtqIdx, s0_prevColdValid)
  when(backendRedirect || wbRedirect.valid || uncacheRedirect.valid || s0_flushFromBpu || s0_prevColdFlushedByBpu) {
    s0_prevColdValid := false.B
    s0_prevColdSegId := 0.U
  }.elsewhen(s0_fire) {
    s0_prevColdValid  := (s0_macroNumSegs > 1.U) && ((s0_coldSegId + 1.U) < s0_macroNumSegs)
    s0_prevColdFtqIdx := s0_fetchBlock(0).ftqIdx
    s0_prevColdSegId  := s0_coldSegId
  }
  private val s1_coldSegId    = RegEnable(s0_coldSegId, 0.U(2.W), s0_fire)
  private val s1_macroNumSegs = RegEnable(s0_macroNumSegs, 1.U(2.W), s0_fire)
  private val s1_macroHash    = RegEnable(s0_macroHash, 0.U(8.W), s0_fire)
  private val s2_coldSegId    = RegEnable(s1_coldSegId, 0.U(2.W), s1_fire)
  private val s2_macroNumSegs = RegEnable(s1_macroNumSegs, 1.U(2.W), s1_fire)
  private val s2_macroHash    = RegEnable(s1_macroHash, 0.U(8.W), s1_fire)

  // Wangjie Rev 4.0 TC-512 Stage-0 Parallel Lookup (single aligned self-contained cacheable fetch block)
  private val s0_tcEligible = s0_fire &&
    s0_fetchBlock(0).valid && !s0_fetchBlock(1).valid &&
    (s0_macroNumSegs <= 1.U) &&
    !s0_prevEndIsHalfRvi &&
    !s0_icacheMeta(0).isUncache &&
    s0_icacheMeta(0).exception.isNone &&
    !s0_icacheMeta(0).isBackendException &&
    !s0_icacheMeta(0).hasSatpFlush

  private val s0_coldTcBank = tcBankOf(s0_fetchBlock(0).startVAddr.toUInt)
  traceCacheBanks.zipWithIndex.foreach { case (tc, b) =>
    val fastProbe0 = tcFastS0Fire0 && (tcFastS0Bank0 === b.B)
    val fastProbe1 = tcFastS0Bank1Fire && (tcFastS0Bank1 === b.B)
    val fastProbe  = fastProbe0 || fastProbe1
    val fastReq    = Mux(fastProbe0, tcFastS0Req0, tcFastS0Req1)
    val filterReq  = Mux(tcFastS0Bank0 === b.B, tcFastS0Req0, tcFastS0Req1)
    tc.io.enable         := frontendParameters.bpuParameters.semantageParameters.EnableTraceCache.B
    tc.io.coherencyFlush := io.coherencyFlush
    tc.io.filterPc       := filterReq.startVAddr.unGuard
    tc.io.filterEndOff   := filterReq.endOffset
    tc.io.filterTaken    := filterReq.taken
    tc.io.s0_reqValid    := fastProbe || (s0_tcEligible && (s0_coldTcBank === b.B))
    tc.io.s0_isFast      := fastProbe
    tc.io.s0_stall       := false.B
    tc.io.s0_flush       := Mux(fastProbe, false.B, s0_flush)
    tc.io.s0_squash      := tcFastS0Squash
    tc.io.s0_startPc     := Mux(fastProbe, fastReq.startVAddr.unGuard, s0_fetchBlock(0).startVAddr.unGuard)
    tc.io.s0_endOffset   := Mux(fastProbe, fastReq.endOffset, s0_fetchBlock(0).takenCfiOffset.bits)
    tc.io.s0_taken       := Mux(fastProbe, fastReq.taken, s0_fetchBlock(0).takenCfiOffset.valid)
    tc.io.s0_fsIsOff     := io.csrFsIsOff
    tc.io.s0_numSegs     := Mux(fastProbe, fastReq.numSegs, 1.U(2.W))
    tc.io.s0_macroHash   := Mux(fastProbe, fastReq.macroHash, 0.U(8.W))
  }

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

  /* ** Phase 9b: Pure-FF Cold-S1/S2 Overlap + Smart TC Re-Entry (breaks Cold-Path Sticky Trap, cuts Cold->TC bubble 2->1 cyc) ** */
  // Cold S1 draining cleanly to S2 (s1_fire) does not use tagSram.r -> TC F0 can safely overlap in parallel using s1_isFastQ.
  // Cold S2 stalling on !io.toIBuffer.ready blocks NEW TC F0 launches (protects 470.lbm & tc_s1_hold) without flushing in-flight F1/F1.5.
  private val ifuColdS1Clean = !s1_valid || (
    s1_fire && !s1_flush &&
    !s1_prevEndHalfRviInfo.valid && !s1_totalEndIsHalfRvi &&
    !s1_icacheMetaIn(0).isUncache && s1_icacheMetaIn(0).exception.isNone &&
    !s1_icacheMetaIn(0).isBackendException && !s1_icacheMetaIn(0).hasSatpFlush
  )
  private val ifuColdS2Clean = !s2_valid || (
    !s2_prevEndIsHalfRviInfo.valid && !s2_totalEndHalfRvi.valid &&
    !s2_useUncacheFetch && !s2_icacheMeta(0).exception.hasException && !wbValidWire
  )
  private val ifuColdAllowTc   = !s0_valid && !s0_prevEndIsHalfRvi && ifuColdS1Clean && ifuColdS2Clean
  private val coldPipeEmpty    = io.fromICache.mainPipeEmpty && ifuColdAllowTc
  private val tcColdS1Overlap  = io.fromICache.mainPipeEmpty && !s0_valid && s1_valid && ifuColdAllowTc

  private val tcMissValidReg   = RegInit(false.B)
  private val tcMissFtqIdxReg  = RegInit(0.U.asTypeOf(new FtqPtr))
  private val tcTooBigValidReg = RegInit(false.B)
  private val tcTooBigPcReg    = RegInit(0.U(VAddrBits.W))
  private val tcFastS1Valid0   = RegInit(false.B)
  private val tcFastS1Valid1   = RegInit(false.B)
  private val tcFastS1SamePc   = RegInit(false.B)
  private val tcFastS1Req0     = RegInit(0.U.asTypeOf(new FtqToIfuTcPeekEntry))
  private val tcFastS1Req1     = RegInit(0.U.asTypeOf(new FtqToIfuTcPeekEntry))
  private val tcFastS1Bank0    = RegInit(false.B)
  private val tcFastS15Valid0  = RegInit(false.B)
  private val tcFastS15Valid1  = RegInit(false.B)
  private val tcFastS15SamePc  = RegInit(false.B)
  private val tcFastS15Req0    = RegInit(0.U.asTypeOf(new FtqToIfuTcPeekEntry))
  private val tcFastS15Req1    = RegInit(0.U.asTypeOf(new FtqToIfuTcPeekEntry))
  private val tcFastS15Bank0   = RegInit(false.B)

  private val tcPeek = fromFtq.tcPeek.req
  private val tcPeek0 = tcPeek(0)
  private val tcPeek1 = tcPeek(1)
  private def tcPeekEligible(r: FtqToIfuTcPeekEntry): Bool = {
    r.valid && !r.hasBackendException && !r.hasSatpFlush &&
      !fromFtq.flushFromBpu.shouldFlushByStage2(r.ftqIdx, true.B) &&
      !fromFtq.flushFromBpu.shouldFlushByStage3(r.ftqIdx, true.B)
  }

  private val tcFastHardFlush = backendRedirect || wbRedirect.valid || uncacheRedirect.valid || io.coherencyFlush || !coldPipeEmpty
  private val tcFastMode = enableTcTrueBypass && coldPipeEmpty &&
    !io.coherencyFlush && !backendRedirect && !wbRedirect.valid && !uncacheRedirect.valid

  // Stage F1.5 (100% Pure-FF Hit/Count! Zero SRAM delay on FTQ consume, ICache hold, Data SRAM read, and IBuffer prevInstrCount)
  tcFastS15Flush0 := tcFastHardFlush ||
    fromFtq.flushFromBpu.shouldFlushByStage2(tcFastS15Req0.ftqIdx, tcFastS15Valid0) ||
    fromFtq.flushFromBpu.shouldFlushByStage3(tcFastS15Req0.ftqIdx, tcFastS15Valid0)
  tcFastS15Flush1 := tcFastS15Flush0 ||
    fromFtq.flushFromBpu.shouldFlushByStage2(tcFastS15Req1.ftqIdx, tcFastS15Valid1) ||
    fromFtq.flushFromBpu.shouldFlushByStage3(tcFastS15Req1.ftqIdx, tcFastS15Valid1)

  private val tcFastS15MatchesHead0 = tcPeek0.valid && (tcFastS15Req0.ftqIdx === tcPeek0.ftqIdx)
  private val tcFastS15MatchesHead1 = tcPeek1.valid && (tcFastS15Req1.ftqIdx === tcPeek1.ftqIdx)
  private val tcFastS15ValidBank0 = Mux(tcFastS15Bank0, traceCacheBanks(1).io.s15_validOut, traceCacheBanks(0).io.s15_validOut)
  private val tcFastS15HitBank0   = Mux(tcFastS15Bank0, traceCacheBanks(1).io.s15_hitOut,   traceCacheBanks(0).io.s15_hitOut)
  private val tcFastS15Cnt0       = Mux(tcFastS15Bank0, traceCacheBanks(1).io.s15_uopCntM1Out, traceCacheBanks(0).io.s15_uopCntM1Out) +& 1.U
  private val tcFastS15ValidBank1 = Mux(
    tcFastS15SamePc,
    tcFastS15ValidBank0,
    Mux(tcFastS15Bank0, traceCacheBanks(0).io.s15_validOut, traceCacheBanks(1).io.s15_validOut)
  )
  private val tcFastS15HitBank1 = Mux(
    tcFastS15SamePc,
    tcFastS15HitBank0,
    Mux(tcFastS15Bank0, traceCacheBanks(0).io.s15_hitOut, traceCacheBanks(1).io.s15_hitOut)
  )
  private val tcFastS15Cnt1 = Mux(
    tcFastS15SamePc,
    tcFastS15Cnt0,
    Mux(tcFastS15Bank0, traceCacheBanks(0).io.s15_uopCntM1Out, traceCacheBanks(1).io.s15_uopCntM1Out) +& 1.U
  )

  private val tcFastS15Hit0 = tcFastS15Valid0 && !tcFastS15Flush0 && tcFastS15MatchesHead0 &&
    tcFastS15ValidBank0 && tcFastS15HitBank0
  private val tcFastS15Miss0 = tcFastS15Valid0 && !tcFastS15Flush0 &&
    (!tcFastS15MatchesHead0 || !tcFastS15ValidBank0 || !tcFastS15HitBank0)
  private val tcFastS15Hit1 = tcFastS15Valid1 && !tcFastS15Flush1 && tcFastS15MatchesHead1 &&
    tcFastS15ValidBank1 && tcFastS15HitBank1
  private val tcFastS15Miss1 = tcFastS15Valid1 && !tcFastS15Flush1 && tcFastS15MatchesHead1 &&
    (!tcFastS15ValidBank1 || !tcFastS15HitBank1)
  // 3.0 GHz Dual-Block Merge: both banks hit AND each block <= 16 uops (guarantees total <= 32, Bank B gated, 16:1 merge mux)
  private val tcFastS15DualHit = tcFastS15Hit0 && tcFastS15Hit1 && (tcFastS15Cnt0 <= 16.U) && (tcFastS15Cnt1 <= 16.U)

  tcFastS15Fire     := tcFastS15Hit0 && s2_ready
  tcFastS15DualFire := tcFastS15DualHit && s2_ready
  tcFastS15Hold     := tcFastS15Hit0 && !s2_ready
  tcFastS15UopCnt   := Mux(tcFastS15DualHit, tcFastS15Cnt0 + tcFastS15Cnt1, tcFastS15Cnt0)
  // If req1 was speculatively probed alongside req0 but could not dual-merge, squash F1 so F0 re-aligns cleanly to req1 next cycle
  private val tcFastS15PartialDrop = tcFastS15Fire && tcFastS15Valid1 && !tcFastS15DualFire

  // Stage F1 (Tag Compare ONLY -> registers into F1.5; flushed cleanly by pure-FF F1.5 miss/flush/partial-drop)
  tcFastS1Flush := tcFastHardFlush || tcFastS15Miss0 || tcFastS15Flush0 || tcFastS15PartialDrop ||
    fromFtq.flushFromBpu.shouldFlushByStage2(tcFastS1Req0.ftqIdx, tcFastS1Valid0) ||
    fromFtq.flushFromBpu.shouldFlushByStage3(tcFastS1Req0.ftqIdx, tcFastS1Valid0)
  private val tcFastS1Flush1 = tcFastS1Flush ||
    fromFtq.flushFromBpu.shouldFlushByStage2(tcFastS1Req1.ftqIdx, tcFastS1Valid1) ||
    fromFtq.flushFromBpu.shouldFlushByStage3(tcFastS1Req1.ftqIdx, tcFastS1Valid1)

  // Stage F0 (Pure-FF 0..4-ahead speculative pair probe -> sustained 2.00 blocks/cycle across Taken branches & page boundaries)
  private val tcFastS1Cnt       = tcFastS1Valid0.asUInt +& tcFastS1Valid1.asUInt
  private val tcFastS15Cnt      = tcFastS15Valid0.asUInt +& tcFastS15Valid1.asUInt
  private val tcFastInFlightCnt = tcFastS1Cnt +& tcFastS15Cnt

  // Bandwidth-aware yield: only yield to Cold Path 2-fetch when idle AND head pair hits a non-self-loop same-bank conflict
  private val tcPeek01SamePc =
    (tcPeek1.startVAddr.toUInt === tcPeek0.startVAddr.toUInt) &&
      (tcPeek1.endOffset === tcPeek0.endOffset) &&
      (tcPeek1.taken === tcPeek0.taken)
  private val tcPeek01SameBank = tcBankOf(tcPeek0.startVAddr.toUInt) === tcBankOf(tcPeek1.startVAddr.toUInt)
  private val tcShouldYieldToTwoFetch =
    (tcFastInFlightCnt === 0.U) && tcPeek01SameBank && !tcPeek01SamePc &&
      io.fromICache.wayLookupCanTwoFetch && fromFtq.tcPeek.rawTwoFetchValid

  private val tcFastS0MissBlocked = (tcFastInFlightCnt === 0.U) && tcMissValidReg && (tcPeek0.ftqIdx === tcMissFtqIdxReg)
  private val tcFastS0Blocked =
    tcFastS0MissBlocked || tcFastS15Hold || tcFastS15Miss0 || tcFastS15Flush0 || tcFastS15PartialDrop || tcShouldYieldToTwoFetch
  tcFastS0Req0 := MuxLookup(tcFastInFlightCnt, tcPeek(0))(Seq(
    0.U -> tcPeek(0),
    1.U -> tcPeek(1),
    2.U -> tcPeek(2),
    3.U -> tcPeek(3),
    4.U -> tcPeek(4)
  ))
  tcFastS0Req1 := MuxLookup(tcFastInFlightCnt, tcPeek(1))(Seq(
    0.U -> tcPeek(1),
    1.U -> tcPeek(2),
    2.U -> tcPeek(3),
    3.U -> tcPeek(4),
    4.U -> tcPeek(5)
  ))
  private val tcFastS0SamePc =
    (tcFastS0Req1.startVAddr.toUInt === tcFastS0Req0.startVAddr.toUInt) &&
      (tcFastS0Req1.endOffset === tcFastS0Req0.endOffset) &&
      (tcFastS0Req1.taken === tcFastS0Req0.taken)
  private val tcFastS0SamePcAllowed =
    tcFastS0SamePc && !(tcTooBigValidReg && (tcFastS0Req0.startVAddr.toUInt === tcTooBigPcReg))
  private val tcFastS0PairAllowed = (tcFastS0Req0.numSegs <= 1.U) && (tcFastS0Req1.numSegs <= 1.U)
  tcFastS0Bank0      := tcBankOf(tcFastS0Req0.startVAddr.toUInt)
  tcFastS0Bank1      := tcBankOf(tcFastS0Req1.startVAddr.toUInt)
  // Phase 4fix6: Pure-FF 6-bit Mini-Tag F0 Presence Filter eliminates ~94% of 2-cycle tcFastHoldMainPipe miss penalties & partial drops
  private val tcFastS0MayHit0 = Mux(tcFastS0Bank0, traceCacheBanks(1).io.filterMayHit, traceCacheBanks(0).io.filterMayHit)
  private val tcFastS0MayHit1 = Mux(tcFastS0Bank1, traceCacheBanks(1).io.filterMayHit, traceCacheBanks(0).io.filterMayHit)
  tcFastS0Fire0      := tcFastMode && (!s2_valid || io.toIBuffer.ready) && tcPeekEligible(tcFastS0Req0) && !tcFastS0Blocked && tcFastS0MayHit0
  tcFastS0Bank1Fire  := tcFastS0Fire0 && tcFastS0PairAllowed && tcPeekEligible(tcFastS0Req1) && (tcFastS0Bank0 =/= tcFastS0Bank1) && tcFastS0MayHit1
  // Phase 3.6: Gate Same-PC 2x replay on s2_ready so IBuffer backpressure never inflates tc_s1_hold
  tcFastS0SamePcFire := tcFastS0Fire0 && tcFastS0PairAllowed && tcPeekEligible(tcFastS0Req1) && tcFastS0SamePcAllowed && s2_ready
  tcFastS0Fire1      := tcFastS0Bank1Fire || tcFastS0SamePcFire
  tcFastS0Squash     := false.B

  // Phase 9b: Smart TC Re-Entry (Pure-FF, 3.0 GHz clean) — breaks the Cold-Path Sticky Trap!
  // When Cold Path is active (!coldPipeEmpty) and head pair is a TC Dual-Hit that Cold Path CANNOT 2-fetch,
  // hold ICacheMainPipe so the in-flight Cold block drains into IFU S1 and TC Dual-Bank re-enters with only 1 bubble cycle.
  private val tcReenterDualMayHit = tcFastS0MayHit0 &&
    (((tcFastS0Bank0 =/= tcFastS0Bank1) && tcFastS0MayHit1) || tcFastS0SamePcAllowed)
  private val tcReenterColdCannotTwoFetch = !(io.fromICache.wayLookupCanTwoFetch && fromFtq.tcPeek.rawTwoFetchValid)
  private val tcReenterHold = enableTcTrueBypass && !coldPipeEmpty &&
    !io.coherencyFlush && !backendRedirect && !wbRedirect.valid && !uncacheRedirect.valid &&
    (tcFastInFlightCnt === 0.U) && !tcFastS0MissBlocked &&
    tcPeekEligible(tcPeek0) && tcPeekEligible(tcPeek1) && tcFastS0PairAllowed &&
    tcReenterDualMayHit && tcReenterColdCannotTwoFetch && s2_ready &&
    !s0_prevEndIsHalfRvi && !s1_prevEndHalfRviInfo.valid && !s1_totalEndIsHalfRvi

  // 3.0 GHz STA: Pure-FF / SRAM-free ICacheMainPipe hold! Drops on the exact cycle F1.5 detects a miss (zero extra bubble).
  io.fromICache.tcFastHoldMainPipe := tcFastS0Fire0 || tcFastS1Valid0 || (tcFastS15Valid0 && !tcFastS15Miss0) || tcReenterHold

  when(tcFastHardFlush || tcFastS15Miss0 || tcFastS15Flush0 || tcFastS15PartialDrop) {
    tcFastS1Valid0 := false.B
    tcFastS1Valid1 := false.B
    tcFastS1SamePc := false.B
  }.elsewhen(tcFastS15Hold) {
    tcFastS1Valid0 := tcFastS1Valid0
    tcFastS1Valid1 := tcFastS1Valid1
    tcFastS1SamePc := tcFastS1SamePc
  }.elsewhen(tcFastS0Fire0) {
    tcFastS1Valid0 := true.B
    tcFastS1Valid1 := tcFastS0Fire1
    tcFastS1SamePc := tcFastS0SamePcFire
    tcFastS1Req0   := tcFastS0Req0
    tcFastS1Req1   := tcFastS0Req1
    tcFastS1Bank0  := tcFastS0Bank0
  }.otherwise {
    tcFastS1Valid0 := false.B
    tcFastS1Valid1 := false.B
    tcFastS1SamePc := false.B
  }

  when(tcFastHardFlush || tcFastS15Flush0 || tcFastS15Miss0 || tcFastS15PartialDrop) {
    tcFastS15Valid0 := false.B
    tcFastS15Valid1 := false.B
    tcFastS15SamePc := false.B
  }.elsewhen(tcFastS15Hold) {
    tcFastS15Valid0 := true.B
    tcFastS15Valid1 := tcFastS15Valid1
    tcFastS15SamePc := tcFastS15SamePc
  }.elsewhen(tcFastS1Valid0 && !tcFastS1Flush) {
    tcFastS15Valid0 := true.B
    tcFastS15Valid1 := tcFastS1Valid1 && !tcFastS1Flush1
    tcFastS15SamePc := tcFastS1SamePc && !tcFastS1Flush1
    tcFastS15Req0   := tcFastS1Req0
    tcFastS15Req1   := tcFastS1Req1
    tcFastS15Bank0  := tcFastS1Bank0
  }.otherwise {
    tcFastS15Valid0 := false.B
    tcFastS15Valid1 := false.B
    tcFastS15SamePc := false.B
  }

  when(tcFastHardFlush) {
    tcTooBigValidReg := false.B
  }.elsewhen(tcFastS15Hit0 && (tcFastS15Cnt0 > 16.U)) {
    tcTooBigValidReg := true.B
    tcTooBigPcReg    := tcFastS15Req0.startVAddr.toUInt
  }.elsewhen(tcFastS15Hit0 && (tcFastS15Cnt0 <= 16.U) && (tcFastS15Req0.startVAddr.toUInt === tcTooBigPcReg)) {
    tcTooBigValidReg := false.B
  }

  when(backendRedirect || wbRedirect.valid || uncacheRedirect.valid || !coldPipeEmpty) {
    tcMissValidReg := false.B
  }.elsewhen(tcFastS15Miss0) {
    tcMissValidReg  := true.B
    tcMissFtqIdxReg := tcFastS15Req0.ftqIdx
  }.elsewhen(tcFastS15PartialDrop && tcFastS15Miss1) {
    tcMissValidReg  := true.B
    tcMissFtqIdxReg := tcFastS15Req1.ftqIdx
  }.elsewhen(tcPeek0.valid && (tcPeek0.ftqIdx =/= tcMissFtqIdxReg)) {
    tcMissValidReg := false.B
  }

  // S2 Dual-Bank TC-1K Fast Path latch (only flushed by redirects that also reset/restore IBuffer enqPtr!)
  s2_tcFastFlush := backendRedirect || wbRedirect.valid || uncacheRedirect.valid
  s2_tcFastValid := ValidHold(tcFastS15Fire, io.toIBuffer.fire && s2_tcFastValid, s2_tcFastFlush)
  private val s2_tcFastReq0     = RegEnable(tcFastS15Req0, tcFastS15Fire)
  private val s2_tcFastReq1     = RegEnable(tcFastS15Req1, tcFastS15Fire)
  private val s2_tcFastBank0     = RegEnable(tcFastS15Bank0, tcFastS15Fire)
  private val s2_tcFastSamePcReg = RegEnable(tcFastS15SamePc, false.B, tcFastS15Fire)
  private val s2_tcFastDualReg   = RegEnable(tcFastS15DualFire, false.B, tcFastS15Fire)
  private val s2_tcFastCnt0Reg   = RegEnable(tcFastS15Cnt0, tcFastS15Fire)
  private val s2_tcFastCntReg    = RegEnable(tcFastS15UopCnt, tcFastS15Fire)
  s2_tcFastDual   := s2_tcFastDualReg
  s2_tcFastUopCnt := s2_tcFastCntReg
  private val s2_tcFastToIBufValid = s2_tcFastValid && !s2_tcFastFlush

  // 3.0 GHz Dual-Bank + Same-PC 2x Replay Merge (16:1 Bank-A-only merge mux + 4:1 IBuffer align mux) -> IBuffer & BPU SPE
  private val s2_tcB0Uops      = Mux(s2_tcFastBank0, traceCacheBanks(1).io.s2_uops, traceCacheBanks(0).io.s2_uops)
  private val s2_tcB1Uops      = Mux(s2_tcFastSamePcReg, s2_tcB0Uops, Mux(s2_tcFastBank0, traceCacheBanks(0).io.s2_uops, traceCacheBanks(1).io.s2_uops))
  private val s2_tcB0IsRvc     = VecInit(Mux(s2_tcFastBank0, traceCacheBanks(1).io.s2_isRvcMask, traceCacheBanks(0).io.s2_isRvcMask).asBools)
  private val s2_tcB1IsRvc     = Mux(s2_tcFastSamePcReg, s2_tcB0IsRvc, VecInit(Mux(s2_tcFastBank0, traceCacheBanks(0).io.s2_isRvcMask, traceCacheBanks(1).io.s2_isRvcMask).asBools))
  private val s2_tcB0PredTaken = VecInit(Mux(s2_tcFastBank0, traceCacheBanks(1).io.s2_predTakenMask, traceCacheBanks(0).io.s2_predTakenMask).asBools)
  private val s2_tcB0EndOff    = Mux(s2_tcFastBank0, traceCacheBanks(1).io.s2_endOffsets, traceCacheBanks(0).io.s2_endOffsets)
  private val s2_tcB1EndOff    = Mux(s2_tcFastSamePcReg, s2_tcB0EndOff, Mux(s2_tcFastBank0, traceCacheBanks(0).io.s2_endOffsets, traceCacheBanks(1).io.s2_endOffsets))
  private val s2_tcB0BrAttr    = Mux(s2_tcFastBank0, traceCacheBanks(1).io.s2_brAttrs, traceCacheBanks(0).io.s2_brAttrs)
  private val s2_tcB1BrAttr    = Mux(s2_tcFastSamePcReg, s2_tcB0BrAttr, Mux(s2_tcFastBank0, traceCacheBanks(0).io.s2_brAttrs, traceCacheBanks(1).io.s2_brAttrs))
  private val s2_tcB0Spe       = Mux(s2_tcFastBank0, traceCacheBanks(1).io.s2_speSummary, traceCacheBanks(0).io.s2_speSummary)
  private val s2_tcB1Spe       = Mux(s2_tcFastSamePcReg, s2_tcB0Spe, Mux(s2_tcFastBank0, traceCacheBanks(0).io.s2_speSummary, traceCacheBanks(1).io.s2_speSummary))

  private val s2_tcB1UopsLo   = VecInit(s2_tcB1Uops.take(16))
  private val s2_tcB1IsRvcLo  = VecInit(s2_tcB1IsRvc.take(16))
  private val s2_tcB1EndOffLo = VecInit(s2_tcB1EndOff.take(16))
  private val s2_tcB1BrAttrLo = VecInit(s2_tcB1BrAttr.take(16))

  private val s2_tcFastMergedUops   = Wire(Vec(FetchBlockInstNum, UInt(32.W)))
  private val s2_tcFastMergedIsRvc  = Wire(Vec(FetchBlockInstNum, Bool()))
  private val s2_tcFastMergedEndOff = Wire(Vec(FetchBlockInstNum, UInt(CfiPositionWidth.W)))
  private val s2_tcFastMergedBrAttr = Wire(Vec(FetchBlockInstNum, new BranchAttribute))
  private val s2_tcFastMergedInB1   = Wire(Vec(FetchBlockInstNum, Bool()))
  for (k <- 0 until FetchBlockInstNum) {
    val inB1  = s2_tcFastDual && (k.U(6.W) >= s2_tcFastCnt0Reg)
    val b1Idx = (k.U(6.W) - s2_tcFastCnt0Reg)(3, 0)
    s2_tcFastMergedUops(k)   := Mux(inB1, s2_tcB1UopsLo(b1Idx), s2_tcB0Uops(k))
    s2_tcFastMergedIsRvc(k)  := Mux(inB1, s2_tcB1IsRvcLo(b1Idx), s2_tcB0IsRvc(k))
    s2_tcFastMergedEndOff(k) := Mux(inB1, s2_tcB1EndOffLo(b1Idx), s2_tcB0EndOff(k))
    s2_tcFastMergedBrAttr(k) := Mux(inB1, s2_tcB1BrAttrLo(b1Idx), s2_tcB0BrAttr(k))
    s2_tcFastMergedInB1(k)   := inB1
  }

  private val s2_tcFastUopMask = Mux(
    s2_tcFastUopCnt(log2Ceil(FetchBlockInstNum)),
    Fill(FetchBlockInstNum, true.B),
    UIntToMask(s2_tcFastUopCnt(log2Ceil(FetchBlockInstNum) - 1, 0), FetchBlockInstNum)
  )
  private val s2_tcFastAlignedValid         = (s2_tcFastUopMask << s2_alignShiftNum).pad(IBufferEnqueueWidth)
  private val s2_tcFastAlignedInstrs        = align(s2_tcFastMergedUops, s2_alignShiftNum)
  private val s2_tcFastAlignedIsRvc         = align(s2_tcFastMergedIsRvc, s2_alignShiftNum)
  private val s2_tcFastAlignedPredTakenMask = align(s2_tcB0PredTaken, s2_alignShiftNum)
  private val s2_tcFastAlignedEndOff        = align(s2_tcFastMergedEndOff, s2_alignShiftNum)
  private val s2_tcFastAlignedBrAttr        = align(s2_tcFastMergedBrAttr, s2_alignShiftNum)
  private val s2_tcFastAlignedInB1          = align(s2_tcFastMergedInB1, s2_alignShiftNum)
  private val s2_tcFastLastLane0            = s2_alignShiftNum +& s2_tcFastCnt0Reg - 1.U
  private val s2_tcFastLastLane1            = s2_alignShiftNum +& s2_tcFastUopCnt - 1.U
  private val s2_tcFastAlignedPc = VecInit((0 until IBufferEnqueueWidth).map { i =>
    val startOff = Mux(s2_tcFastAlignedIsRvc(i), s2_tcFastAlignedEndOff(i), s2_tcFastAlignedEndOff(i) - 1.U)
    val macroBaseUInt = Mux(
      !startOff(4),
      s2_tcFastReq0.startVAddr.unGuard.toUInt,
      Mux(
        (s2_tcFastReq0.numSegs === 2.U) || !startOff(3),
        s2_tcFastReq0.seg1Pc.unGuard.toUInt - 32.U,
        s2_tcFastReq0.seg2Pc.unGuard.toUInt - 48.U
      )
    )
    val normalBaseUInt = Mux(
      s2_tcFastAlignedInB1(i),
      s2_tcFastReq1.startVAddr.unGuard.toUInt,
      s2_tcFastReq0.startVAddr.unGuard.toUInt
    )
    val baseStartUInt = Mux(s2_tcFastReq0.numSegs > 1.U, macroBaseUInt, normalBaseUInt)
    PcInit(baseStartUInt + (startOff << 1).asUInt)
  })
  private val s2_tcFastAlignedFoldPc = VecInit(s2_tcFastAlignedPc.map(pc => XORFold(pc(VAddrBits - 1, 1), MemPredPCWidth)))
  private val s2_tcFastPredTaken = VecInit((0 until IBufferEnqueueWidth).map { i =>
    Mux(
      s2_tcFastReq0.numSegs > 1.U,
      s2_tcFastAlignedValid(i) && s2_tcFastAlignedPredTakenMask(i),
      (s2_tcFastReq0.taken && (i.U === s2_tcFastLastLane0)) ||
        (s2_tcFastDual && s2_tcFastReq1.taken && (i.U === s2_tcFastLastLane1))
    )
  })
  private val s2_tcFastIsLastInFtq = VecInit((0 until IBufferEnqueueWidth).map { i =>
    s2_tcFastAlignedValid(i) && ((i.U === s2_tcFastLastLane0) || (s2_tcFastDual && (i.U === s2_tcFastLastLane1)))
  })
  private val s2_tcFastSpeCombined = WireInit(s2_tcB0Spe)
  s2_tcFastSpeCombined.sltRdMask  := s2_tcB0Spe.sltRdMask | Mux(s2_tcFastDual, s2_tcB1Spe.sltRdMask, 0.U)
  s2_tcFastSpeCombined.loadRdMask := s2_tcB0Spe.loadRdMask | Mux(s2_tcFastDual, s2_tcB1Spe.loadRdMask, 0.U)
  s2_tcFastSpeCombined.callValid  := s2_tcB0Spe.callValid || (s2_tcFastDual && s2_tcB1Spe.callValid)
  s2_tcFastSpeCombined.retValid   := s2_tcB0Spe.retValid || (s2_tcFastDual && s2_tcB1Spe.retValid)

  XSError(s2_valid && s2_tcFastValid, "IFU: Cold S2 and TC-1K Fast Path S2 must be mutually exclusive!")

  XSPerfAccumulate("tc_fast_probe", tcFastS0Fire0)
  XSPerfAccumulate("tc_fast_dual_probe", tcFastS0Fire1)
  XSPerfAccumulate("tc_fast_hit_consume", tcFastS15Fire)
  XSPerfAccumulate("tc_fast_dual_consume", tcFastS15DualFire)
  XSPerfAccumulate("tc_fast_miss", tcFastS15Miss0)
  XSPerfAccumulate("tc_fast_to_ibuffer", io.toIBuffer.fire && s2_tcFastValid)
  XSPerfAccumulate("tc_fast_dual_to_ibuffer", io.toIBuffer.fire && s2_tcFastValid && s2_tcFastDual)
  XSPerfAccumulate("tc_fast_samepc_dual_probe", tcFastS0SamePcFire)
  XSPerfAccumulate("tc_fast_samepc_dual_consume", tcFastS15DualFire && tcFastS15SamePc)
  XSPerfAccumulate("tc_fast_yield_two_fetch", tcFastMode && tcShouldYieldToTwoFetch)
  XSPerfAccumulate("tc_fast_reenter_hold", tcReenterHold)
  XSPerfAccumulate("tc_fast_cold_s1_overlap", tcFastS0Fire0 && tcColdS1Overlap)

  /* ** Wangjie Rev 4.0 + Phase 3.5 Dual-Bank + Same-PC 2x TC-1K Hot-Path Bypass, Self-Check & Cold TFB Commit ** */
  private val tcFastPipelineActive = tcFastS0Fire0 || tcFastS1Valid0 || tcFastS15Valid0
  traceCacheBanks.zipWithIndex.foreach { case (tc, b) =>
    val isS15Bank0 = tcFastS15Valid0 && (tcFastS15Bank0 === b.B)
    val isS15Bank1 = tcFastS15Valid1 && !tcFastS15SamePc && ((!tcFastS15Bank0) === b.B)
    tc.io.fastMode     := tcFastPipelineActive
    tc.io.fastS15Fire  := (isS15Bank0 && tcFastS15Fire) || (isS15Bank1 && tcFastS15DualFire)
    tc.io.fastS15Hold  := tcFastS15Hold
    tc.io.fastS15Flush := (isS15Bank0 && (tcFastS15Flush0 || tcFastS15Miss0)) ||
      (isS15Bank1 && (tcFastS15Flush1 || tcFastS15Miss0 || (tcFastS15Fire && !tcFastS15DualFire)))
    tc.io.s1_fire      := s1_fire
    tc.io.s1_hold      := tcFastS15Hold
    tc.io.s1_flush     := Mux(
      tcFastS1Valid0,
      Mux(tcFastS1Valid1 && !tcFastS1SamePc && ((!tcFastS1Bank0) === b.B), tcFastS1Flush1, tcFastS1Flush),
      s1_flush
    )
    tc.io.s2_fire      := s2_fire
    tc.io.s2_flush     := Mux(s2_tcFastValid, s2_tcFastFlush, s2_flush)
  }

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

  private val s2_coldTcBank      = tcBankOf(s2_fetchBlock(0).startVAddr.toUInt)
  private val s2_coldTcHit       = Mux(s2_coldTcBank, traceCacheBanks(1).io.s2_hit, traceCacheBanks(0).io.s2_hit)
  private val s2_coldTcRespValid = Mux(s2_coldTcBank, traceCacheBanks(1).io.s2_respValid, traceCacheBanks(0).io.s2_respValid)
  private val s2_coldTcUopCntM1  = Mux(s2_coldTcBank, traceCacheBanks(1).io.s2_uopCntM1, traceCacheBanks(0).io.s2_uopCntM1)
  private val s2_coldTcUops      = Mux(s2_coldTcBank, traceCacheBanks(1).io.s2_uops, traceCacheBanks(0).io.s2_uops)
  private val s2_coldTcSpe       = Mux(s2_coldTcBank, traceCacheBanks(1).io.s2_speSummary, traceCacheBanks(0).io.s2_speSummary)

  private val s2_tcBypassActive = s2_valid && !s2_tcFastValid && s2_coldTcHit && s2_tcCleanBlock
  private val s2_tcAlignedUops  = align(s2_coldTcUops, s2_alignShiftNum)

  private val s2_finalExpandedInstrDataVec = VecInit((0 until IBufferEnqueueWidth).map { i =>
    Mux(s2_tcBypassActive && s2_fixedInstrValid(i), s2_tcAlignedUops(i), s2_expandedInstrDataVec(i))
  })
  s2_expandedInstrVec.zip(s2_finalExpandedInstrDataVec).foreach { case (instr, expandedData) =>
    instr.data := expandedData
  }

  // Hardware bit-exact cycle-by-cycle verification between TC-1K hot uops and cold RVC expanders
  private val s2_tcUopMismatch = VecInit((0 until IBufferEnqueueWidth).map { i =>
    s2_fixedInstrValid(i) && (s2_tcAlignedUops(i) =/= s2_expandedInstrDataVec(i))
  }).asUInt.orR
  XSError(
    s2_fire && s2_tcBypassActive && (((s2_coldTcUopCntM1 +& 1.U) =/= s2_instrCount) || s2_tcUopMismatch),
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
  private val s2_unshiftedPredTakenMask = VecInit((0 until 32).map { k =>
    MuxLookup(s2_alignShiftNum, s2_expandedInstrVec(k).isPredTaken)(Seq(
      0.U -> s2_expandedInstrVec(k).isPredTaken,
      1.U -> s2_expandedInstrVec(k + 1).isPredTaken,
      2.U -> s2_expandedInstrVec(k + 2).isPredTaken,
      3.U -> s2_expandedInstrVec(k + 3).isPredTaken
    ))
  }).asUInt

  // Phase 4 (Scheme A): Cold-path 5-bit ftqOffset shift + 32-uop Macro Trace Fill Buffer (MTFB)
  private val s2_coldIsMacro = s2_macroNumSegs > 1.U
  private val s2_coldSegShift = Mux(
    s2_coldIsMacro,
    MuxLookup(s2_coldSegId, 0.U(CfiPositionWidth.W))(Seq(
      0.U -> 0.U(CfiPositionWidth.W),
      1.U -> 16.U(CfiPositionWidth.W),
      2.U -> 24.U(CfiPositionWidth.W)
    )),
    0.U(CfiPositionWidth.W)
  )
  private val s2_isLastSeg = !s2_coldIsMacro || ((s2_coldSegId + 1.U) >= s2_macroNumSegs)

  private val mtfbValid         = RegInit(false.B)
  private val mtfbFtqIdx        = RegInit(0.U.asTypeOf(new FtqPtr))
  private val mtfbStartPc       = RegInit(0.U.asTypeOf(Pc()))
  private val mtfbEndOffset     = RegInit(0.U(CfiPositionWidth.W))
  private val mtfbTaken         = RegInit(false.B)
  private val mtfbFsIsOff       = RegInit(false.B)
  private val mtfbNumSegs       = RegInit(1.U(2.W))
  private val mtfbMacroHash     = RegInit(0.U(8.W))
  private val mtfbCnt           = RegInit(0.U(6.W))
  private val mtfbHasBranch     = RegInit(false.B)
  private val mtfbUops          = Reg(Vec(32, UInt(32.W)))
  private val mtfbIsRvcMask     = RegInit(0.U(32.W))
  private val mtfbPredTakenMask = RegInit(0.U(32.W))
  private val mtfbEndOffsets    = Reg(Vec(32, UInt(CfiPositionWidth.W)))
  private val mtfbBrAttrs       = Reg(Vec(32, new BranchAttribute))
  private val mtfbSpeSummary    = RegInit(0.U(66.W))

  private val s2_coldMacroSegFire = s2_fire && s2_valid && !s2_flush && !s2_tcFastValid && s2_coldIsMacro
  private val mtfbSegBase         = Mux(s2_coldSegId === 0.U, 0.U(6.W), mtfbCnt)
  private val mtfbTotalCnt        = mtfbSegBase +& s2_instrCount.pad(6)
  private val mtfbSegCleanOk = s2_tcCleanBlock && (mtfbTotalCnt <= 32.U) &&
    ((s2_coldSegId === 0.U) || (mtfbValid && (mtfbFtqIdx === s2_fetchBlock(0).ftqIdx)))
  private val s2_curSegValidMask = Mux(
    s2_instrCount(log2Ceil(FetchBlockInstNum)),
    Fill(32, true.B),
    UIntToMask(s2_instrCount(log2Ceil(FetchBlockInstNum) - 1, 0), 32)
  )
  private val mtfbNextUops       = Wire(Vec(32, UInt(32.W)))
  private val mtfbNextEndOffsets = Wire(Vec(32, UInt(CfiPositionWidth.W)))
  private val mtfbNextBrAttrs    = Wire(Vec(32, new BranchAttribute))
  for (k <- 0 until 32) {
    val inCur  = k.U(6.W) >= mtfbSegBase
    val srcIdx = (k.U(5.W) - mtfbSegBase(4, 0))
    mtfbNextUops(k)       := Mux(inCur, s2_unshiftedColdUops(srcIdx), mtfbUops(k))
    mtfbNextEndOffsets(k) := Mux(inCur, s2_unshiftedEndOffsets(srcIdx) + s2_coldSegShift, mtfbEndOffsets(k))
    mtfbNextBrAttrs(k)    := Mux(inCur, s2_unshiftedBrAttrs(srcIdx), mtfbBrAttrs(k))
  }
  private val mtfbNextIsRvcMask = Mux(s2_coldSegId === 0.U, 0.U(32.W), mtfbIsRvcMask) |
    ((s2_unshiftedIsRvcMask & s2_curSegValidMask) << mtfbSegBase(4, 0))(31, 0)
  private val mtfbNextPredTakenMask = Mux(s2_coldSegId === 0.U, 0.U(32.W), mtfbPredTakenMask) |
    ((s2_unshiftedPredTakenMask & s2_curSegValidMask) << mtfbSegBase(4, 0))(31, 0)
  private val mtfbNextSpeSummary = Mux(s2_coldSegId === 0.U, 0.U(66.W), mtfbSpeSummary) |
    Cat(s2_speSltMask, s2_speLoadMask, s2_blockHasCall, s2_blockHasRet)
  private val mtfbCommitValid = s2_coldMacroSegFire && mtfbSegCleanOk && s2_isLastSeg && (s2_coldSegId =/= 0.U)

  when(s2_flush || io.coherencyFlush) {
    mtfbValid := false.B
  }.elsewhen(s2_coldMacroSegFire) {
    when(mtfbSegCleanOk && !s2_isLastSeg) {
      mtfbValid         := true.B
      mtfbCnt           := mtfbTotalCnt(5, 0)
      mtfbHasBranch     := Mux(s2_coldSegId === 0.U, s2_blockHasBranch, mtfbHasBranch || s2_blockHasBranch)
      mtfbUops          := mtfbNextUops
      mtfbIsRvcMask     := mtfbNextIsRvcMask
      mtfbPredTakenMask := mtfbNextPredTakenMask
      mtfbEndOffsets    := mtfbNextEndOffsets
      mtfbBrAttrs       := mtfbNextBrAttrs
      mtfbSpeSummary    := mtfbNextSpeSummary
      when(s2_coldSegId === 0.U) {
        mtfbFtqIdx    := s2_fetchBlock(0).ftqIdx
        mtfbStartPc   := s2_fetchBlock(0).startVAddr.unGuard
        mtfbEndOffset := s2_fetchBlock(0).takenCfiOffset.bits
        mtfbTaken     := s2_fetchBlock(0).takenCfiOffset.valid
        mtfbFsIsOff   := io.csrFsIsOff
        mtfbNumSegs   := s2_macroNumSegs
        mtfbMacroHash := s2_macroHash
      }
    }.otherwise {
      mtfbValid := false.B
    }
  }

  private val s2_coldFillValid = s2_fire && s2_valid && !s2_flush && !s2_tcFastValid && !s2_coldIsMacro && s2_tcCleanBlock && !s2_tcBypassActive
  private val mtfbTcBank       = tcBankOf(mtfbStartPc.toUInt)
  traceCacheBanks.zipWithIndex.foreach { case (tc, b) =>
    val doMacroFill  = mtfbCommitValid && (mtfbTcBank === b.B)
    val doNormalFill = s2_coldFillValid && (s2_coldTcBank === b.B)
    tc.io.fillValid         := doMacroFill || doNormalFill
    tc.io.fillIsMacro       := doMacroFill
    tc.io.fillNumSegs       := Mux(doMacroFill, mtfbNumSegs, 1.U(2.W))
    tc.io.fillMacroHash     := Mux(doMacroFill, mtfbMacroHash, 0.U(8.W))
    tc.io.fillStartPc       := Mux(doMacroFill, mtfbStartPc, s2_fetchBlock(0).startVAddr.unGuard)
    tc.io.fillEndOffset     := Mux(doMacroFill, mtfbEndOffset, s2_fetchBlock(0).takenCfiOffset.bits)
    tc.io.fillTaken         := Mux(doMacroFill, mtfbTaken, s2_fetchBlock(0).takenCfiOffset.valid)
    tc.io.fillFsIsOff       := Mux(doMacroFill, mtfbFsIsOff, io.csrFsIsOff)
    tc.io.fillUopCnt        := Mux(doMacroFill, mtfbTotalCnt(5, 0), s2_instrCount.pad(6))
    tc.io.fillHasBranch     := Mux(doMacroFill, mtfbHasBranch || s2_blockHasBranch, s2_blockHasBranch)
    tc.io.fillUops          := Mux(doMacroFill, mtfbNextUops, s2_unshiftedColdUops)
    tc.io.fillIsRvcMask     := Mux(doMacroFill, mtfbNextIsRvcMask, s2_unshiftedIsRvcMask)
    tc.io.fillPredTakenMask := Mux(doMacroFill, mtfbNextPredTakenMask, s2_unshiftedPredTakenMask)
    tc.io.fillEndOffsets    := Mux(doMacroFill, mtfbNextEndOffsets, s2_unshiftedEndOffsets)
    tc.io.fillBrAttrs       := Mux(doMacroFill, mtfbNextBrAttrs, s2_unshiftedBrAttrs)
    tc.io.fillSpeSummary    := Mux(doMacroFill, mtfbNextSpeSummary, Cat(s2_speSltMask, s2_speLoadMask, s2_blockHasCall, s2_blockHasRet))
  }
  XSPerfAccumulate("semantage_mtfb_commit", mtfbCommitValid)

  toFtq.tcFeedback.respValid        := (s2_fire && s2_valid && !s2_flush && s2_coldTcRespValid && s2_tcCleanBlock) ||
    (s2_fire && s2_tcFastValid && !s2_tcFastFlush)
  toFtq.tcFeedback.hit              := s2_tcFastValid || s2_tcBypassActive
  toFtq.tcFeedback.grantPf          := traceCacheBanks(0).io.s1_grantPf && traceCacheBanks(1).io.s1_grantPf
  toFtq.tcFeedback.tcFastConsume     := tcFastS15Fire
  toFtq.tcFeedback.tcFastConsumeTwo  := tcFastS15DualFire
  toFtq.tcFeedback.macroRejectValid  := s2_coldMacroSegFire && !mtfbSegCleanOk
  toFtq.tcFeedback.macroRejectFtqIdx := s2_fetchBlock(0).ftqIdx.value

  /* ** send to IBuffer (Phase 3.3 / 4: unified Cold S2 + Dual-Bank & 3-Taken Macro TC Fast Path S2, zero IBuffer changes) ** */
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
      Mux(s2_tcFastAlignedInB1(i), s2_tcFastReq1.ftqIdx, s2_tcFastReq0.ftqIdx),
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
  private val s2_coldAllowLast       = s2_isLastSeg || s2_hasPredecFault || s2_icacheMeta(0).exception.hasException || s2_rvcExceptionMask.orR

  io.toIBuffer.bits.isLastInFtqEntry := VecInit((0 until IBufferEnqueueWidth).map { i =>
    val coldLast =
      if (i == IBufferEnqueueWidth - 1) enq(i)
      else enq(i) ^ ((select(i) === select(i + 1)) & enq(i + 1))
    Mux(s2_tcFastValid, s2_tcFastIsLastInFtq(i), coldLast && s2_coldAllowLast)
  })
  io.toIBuffer.bits.instrEndOffset.zipWithIndex.foreach { case (a, i) =>
    a.predTaken := Mux(s2_tcFastValid, s2_tcFastPredTaken(i), s2_expandedInstrVec(i).isPredTaken && !s2_useUncacheFetch)
    a.offset    := Mux(s2_tcFastValid, s2_tcFastAlignedEndOff(i), s2_endOffsetVec(i) + Mux(s2_useUncacheFetch, 0.U, s2_coldSegShift))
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

  // Wangjie SEMANTAGE Rev 4.0 + Phase 3.3 Dual-Bank TC-1K Stage-2 Stream (Hot 66b SPE Sideband + Expanded Lanes) -> BPU SPE
  private val s2_selectedTcSpe = Mux(s2_tcFastValid, s2_tcFastSpeCombined, s2_coldTcSpe)
  io.toBpuSpe.fire          := s2_fire && (s2_tcFastValid || !s2_useUncacheFetch)
  io.toBpuSpe.tcHit         := s2_tcFastValid || s2_tcBypassActive
  io.toBpuSpe.tcSpe         := s2_selectedTcSpe
  io.toBpuSpe.tcSpe.valid   := (s2_tcFastValid || s2_tcBypassActive) && s2_selectedTcSpe.valid
  io.toBpuSpe.blockStart    := VecInit((0 until FetchPorts).map { i =>
    if (i == 0) Mux(s2_tcFastValid, s2_tcFastReq0.startVAddr.unGuard, s2_fetchBlock(0).startVAddr.unGuard)
    else Mux(s2_tcFastValid, s2_tcFastReq1.startVAddr.unGuard, s2_fetchBlock(1).startVAddr.unGuard)
  })
  io.toBpuSpe.blockValid    := VecInit((0 until FetchPorts).map { i =>
    if (i == 0) Mux(s2_tcFastValid, true.B, s2_firstValid)
    else Mux(s2_tcFastValid, s2_tcFastDual, s2_secondValid)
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
  private val wbColdSegId       = RegEnable(s2_coldSegId, 0.U(2.W), wbEnable)
  private val wbColdSegShift    = RegEnable(s2_coldSegShift, 0.U(CfiPositionWidth.W), wbEnable)

  s2_wbNotFlush := (wbAlignFetchBlock(0).ftqIdx === s2_fetchBlock(0).ftqIdx) && (wbColdSegId === s2_coldSegId) && s2_valid && wbValid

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
    b.bits.canTrain  := canTrain && (wbColdSegId === 0.U)
    b.bits.ftqIdx    := Mux(select, ftqIdx(1), ftqIdx(0))
    b.bits.pc        := Mux(select, startAddr(1), startAddr(0) - (wbColdSegShift << 1).asUInt)
    b.bits.taken     := checkerRedirect.bits.taken
    b.bits.ftqOffset := checkerRedirect.bits.endOffset + wbColdSegShift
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
  perfAnalyzer.io.ifuPerfCtrl.fromFtqBubble    := !io.fromICache.req.valid && io.fromICache.req.ready && !s2_tcFastValid && !tcFastPipelineActive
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
  perfAnalyzer.io.perfInfo.toIBufferInfo.startVAddr(0) := Mux(s2_tcFastValid, s2_tcFastReq0.startVAddr.toUInt, s2_fetchBlock(0).startVAddr.toUInt)
  perfAnalyzer.io.perfInfo.toIBufferInfo.startVAddr(1) := Mux(s2_tcFastValid, s2_tcFastReq1.startVAddr.toUInt, s2_fetchBlock(1).startVAddr.toUInt)
  io.toIBuffer.bits.topdownInfo                        := perfAnalyzer.io.topdownOut.topdown

  XSPerfAccumulate("2fetch_to_ibuffer", io.toIBuffer.fire && s2_secondValid)
}
