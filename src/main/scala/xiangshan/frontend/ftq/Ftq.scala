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
//
// Acknowledgement
// This implementation is inspired by several key papers:
// [1] Glenn Reinman, Todd Austin, and Brad Calder. "[A scalable front-end architecture for fast instruction delivery.]
// (https://doi.org/10.1109/ISCA.1999.765954)" 26th International Symposium on Computer Architecture (ISCA). 1999.

package xiangshan.frontend.ftq

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.DataHoldBypass
import utility.HasCircularQueuePtrHelper
import utility.HasPerfEvents
import utility.UIntToMask
import utility.XSError
import utility.XSPerfAccumulate
import utility.XSPerfHistogram
import utility.XSPerfRolling
import utility.XSPerfSeqAccumulate
import utility.XSPerfSeqRolling
import xiangshan.RedirectLevel
import xiangshan.SoftIPrefetchBundle
import xiangshan.TopDownCounters
import xiangshan.backend.CtrlToFtqIO
import xiangshan.frontend.BackendRedirectTopdown
import xiangshan.frontend.BlameBpuSource
import xiangshan.frontend.BpuToFtqIO
import xiangshan.frontend.ExceptionType
import xiangshan.frontend.FrontendTopDownBundle
import xiangshan.frontend.FtqToBpuIO
import xiangshan.frontend.FtqToICacheIO
import xiangshan.frontend.FtqToIfuIO
import xiangshan.frontend.GuardedPcInit
import xiangshan.frontend.IfuToFtqIO
import xiangshan.frontend.PcInit
import xiangshan.frontend.TwoPrefetchCase
import xiangshan.frontend.bpu.BpuCommitMeta
import xiangshan.frontend.bpu.BpuPredictionSource
import xiangshan.frontend.bpu.BpuRedirectMeta
import xiangshan.frontend.bpu.BpuResolveMeta
import xiangshan.frontend.bpu.BpuTrain
import xiangshan.frontend.bpu.BranchAttribute
import xiangshan.frontend.bpu.BranchInfo
import xiangshan.frontend.bpu.CompareMatrix
import xiangshan.frontend.bpu.HalfAlignHelper
import xiangshan.frontend.bpu.semantage.SemantageFtqSlotTraj
import xiangshan.frontend.bpu.semantage.SemantageShadowPrefetcher
import xiangshan.frontend.icache.ICacheDataHelper
import xiangshan.frontend.icache.ICacheToFtqIO
import xiangshan.frontend.icache.TwoFetchFailReason

class Ftq(implicit p: Parameters) extends FtqModule
    with HalfAlignHelper
    with HasPerfEvents
    with HasCircularQueuePtrHelper
    with IfuRedirectReceiver
    with BackendRedirectReceiver
    with ICacheDataHelper {

  class FtqIO extends FtqBundle {
    val fromBpu: BpuToFtqIO = Flipped(new BpuToFtqIO)
    val toBpu:   FtqToBpuIO = new FtqToBpuIO

    val fromIfu: IfuToFtqIO = Flipped(new IfuToFtqIO)
    val toIfu:   FtqToIfuIO = new FtqToIfuIO

    val fromICache: ICacheToFtqIO = Flipped(new ICacheToFtqIO)
    val toICache:   FtqToICacheIO = new FtqToICacheIO

    val fromBackend: CtrlToFtqIO = Flipped(new CtrlToFtqIO)
    val toBackend:   FtqToCtrlIO = new FtqToCtrlIO

    // ldu -> frontend (prefetch.i instruction handling)
    val softPrefetch: Vec[Valid[SoftIPrefetchBundle]] =
      Vec(backendParams.LduCnt, Flipped(Valid(new SoftIPrefetchBundle)))

    // Topdown analysis
    val backendRedirectTopdown: BackendRedirectTopdown = Output(new BackendRedirectTopdown)
  }

  val io: FtqIO = IO(new FtqIO)

  // FTQ pointers. All the pointers mean the pointed entry is *to be* processed, not already processed.
  // For example, bpuPtr points to the entry that BPU prepares to write,
  // and commitPtr points to the entry to be committed by backend.
  private val bpuPtr    = RegInit(FtqPtrVec())
  private val pfPtr     = RegInit(FtqPtrVec(2))
  private val fetchPtr  = RegInit(FtqPtrVec(3))
  private val commitPtr = RegInit(FtqPtrVec(2))

  // pnrPtr is the "Point of No Return" of Bpu: the oldest entry Bpu can still take back. Every older entry has left
  // Bpu's last override stage, so it cannot be flushed from within Ftq, and can safely be handed to later pipelines
  private val pnrPtr = RegInit(FtqPtrVec())

  XSError(bpuPtr < fetchPtr && !isFull(bpuPtr(0), fetchPtr(0)), "fetchPtr runs ahead of bpuPtr")
  XSError(bpuPtr < pfPtr && !isFull(bpuPtr(0), pfPtr(0)), "pfPtr runs ahead of bpuPtr")
  XSError(pnrPtr > bpuPtr && !isFull(pnrPtr(0), bpuPtr(0)), "pnrPtr runs ahead of bpuPtr")

  // an entry has passed the point of no return, so Bpu can no longer override it
  private def passedPnr(ptr: FtqPtr): Bool = pnrPtr > ptr

  // entryQueue stores predictions made by BPU.
  private val entryQueue = Reg(Vec(FtqSize, new FtqEntry))

  // metaQueueRedirect stores speculation information needed by BPU when redirect happens.
  private val metaQueueRedirect = Reg(Vec(FtqSize, new BpuRedirectMeta))

  // metaQueueCommit stores call/return information needed by RAS after the call/return is committed.
  private val metaQueueCommit = Reg(Vec(FtqSize, new BpuCommitMeta))

  // metaQueueResolve stores information needed to train BPU.
  private val metaQueueResolve = Reg(Vec(FtqSize, new BpuResolveMeta))

  // resolveQueue caches branch resolve information from backend.
  private val resolveQueue = Module(new ResolveQueue)

  // prefetchQueue stores non-FDIP prefetch requests (Zicbop prefetch.i + SEMANTAGE Shadow Prefetcher) and send to ICache.
  private val prefetchQueue = Module(new PrefetchQueue)

  // Wangjie SEMANTAGE ITLB-Gated Macro-Twig Shadow Prefetcher
  private val shadowPrefetcher = Module(new SemantageShadowPrefetcher)

  // Wangjie SEMANTAGE Lookahead 64-entry FTQ Multi-Slot Trajectory & Intra-Block Partial Rollback Table
  private val enableFtqPartialRollback =
    frontendParameters.bpuParameters.semantageParameters.EnableFtqPartialRollback.B
  private val slotTrajQueue  = RegInit(VecInit.fill(FtqSize)(0.U.asTypeOf(new SemantageFtqSlotTraj)))
  private val macroHashQueue = RegInit(VecInit.fill(FtqSize)(0.U(8.W)))

  // perfQueue stores information for performance monitoring. These queues should not exist in hardware
  private val perfQueue = Reg(Vec(FtqSize, new PerfMeta))

  private val (backendRedirectFtqIdxInAdvance, backendRedirect) = receiveBackendRedirect(io.fromBackend)

  private val specTopAddr = metaQueueRedirect(io.fromIfu.wbRedirect.bits.ftqIdx.value).ras.topRetAddr.toUInt
  private val (ifuRedirectFtqIdxInAdvance, ifuRedirect, ifuResolve) = receiveIfuRedirect(
    io.fromIfu.wbRedirect,
    specTopAddr,
    backendRedirect.valid
  )

  // redirectFtqIdxInAdvance is always one cycle ahead of redirect
  private val redirectFtqIdxInAdvance = Mux(
    backendRedirectFtqIdxInAdvance.valid,
    backendRedirectFtqIdxInAdvance.bits,
    ifuRedirectFtqIdxInAdvance.bits
  )

  private val redirect = Mux(backendRedirect.valid, backendRedirect, ifuRedirect)

  // Instruction page fault, guest page fault, and access fault are checked by backend and sent with redirect requests.
  private val backendException = RegInit(ExceptionType.None)
  private val hasSatpFlush     = RegInit(false.B)
  private val backendFlagPtr   = RegInit(FtqPtr(false.B, 0.U))
  private def hasBackendFlag   = backendException.hasException || hasSatpFlush
  when(backendRedirect.valid) {
    val exception = ExceptionType.fromBackend(backendRedirect.bits)
    backendException := exception
    hasSatpFlush     := backendRedirect.bits.satpFlush
    when(backendRedirect.bits.hasBackendFault || backendRedirect.bits.satpFlush) {
      backendFlagPtr := backendRedirect.bits.newFtqIdx
    }
  }.elsewhen(distanceBetween(fetchPtr(0), backendFlagPtr) >= 3.U) {
    // We cannot clear backendException flag too early (e.g. once fetch fire),
    // bpu may do an override and the flag can be lost in such case.
    // Here we use a magic number 3 (the length of ifu pipeline):
    //   if fetchPtr is ahead 3 fetch blocks, the marked block should be in ibuffer and cannot be flushed by bpu.
    backendException := ExceptionType.None
    hasSatpFlush     := false.B
  }

  // --------------------------------------------------------------------------------
  // Interaction with BPU
  // --------------------------------------------------------------------------------

  private val bpTrainStallCnt = RegInit(0.U((log2Ceil(BpTrainStallLimit) + 1).W))
  when(io.toBpu.train.valid && !io.toBpu.train.ready) {
    bpTrainStallCnt := bpTrainStallCnt + 1.U
  }.otherwise {
    bpTrainStallCnt := 0.U
  }

  // We limit the distance between BP and IF and stall counts of BP train so that branch update can be written back to
  // BPU
  io.fromBpu.prediction.ready := distanceBetween(bpuPtr(0), commitPtr(0)) < FtqSize.U &&
    distanceBetween(bpuPtr(0), fetchPtr(0)) < PrefetchDepth.U &&
    bpTrainStallCnt < BpTrainStallLimit.U
  io.fromBpu.meta.ready := true.B

  private val prediction = io.fromBpu.prediction

  private val bpuS2Redirect = prediction.valid && prediction.bits.s2Override
  private val bpuS3Redirect = prediction.valid && prediction.bits.s3Override

  io.toBpu.bpuPtr := bpuPtr(0)
  private val bpuEnqueue = prediction.fire && !redirect.valid

  private val predictionPtr = MuxCase(
    bpuPtr(0),
    Seq(
      prediction.bits.s3Override -> io.fromBpu.s3FtqPtr,
      prediction.bits.s2Override -> io.fromBpu.s2FtqPtr
    )
  )

  when(prediction.bits.s3Override) {
    bpuPtr := io.fromBpu.s3FtqPtr + 1.U
  }.elsewhen(prediction.bits.s2Override) {
    bpuPtr := io.fromBpu.s2FtqPtr + 1.U
  }.elsewhen(bpuEnqueue) {
    bpuPtr := bpuPtr + 1.U
  }

  when((prediction.fire || bpuS2Redirect || bpuS3Redirect) && !redirect.valid) {
    entryQueue(predictionPtr.value).startPc     := prediction.bits.startPc
    entryQueue(predictionPtr.value).taken       := prediction.bits.taken
    entryQueue(predictionPtr.value).endPosition := prediction.bits.endPosition
    entryQueue(predictionPtr.value).numSegs     := prediction.bits.numSegs
    entryQueue(predictionPtr.value).seg1Pc      := prediction.bits.seg1Pc
    entryQueue(predictionPtr.value).seg2Pc      := prediction.bits.seg2Pc
    entryQueue(predictionPtr.value).seg1EndPos  := prediction.bits.seg1EndPos
    entryQueue(predictionPtr.value).seg2EndPos  := prediction.bits.seg2EndPos
    entryQueue(predictionPtr.value).seg1Taken   := prediction.bits.seg1Taken
    entryQueue(predictionPtr.value).seg2Taken   := prediction.bits.seg2Taken
    macroHashQueue(predictionPtr.value)         := prediction.bits.macroHash

    slotTrajQueue(predictionPtr.value).condSlotMask      := prediction.bits.condSlotMask
    slotTrajQueue(predictionPtr.value).predDirMask       := prediction.bits.predDirMask
    slotTrajQueue(predictionPtr.value).callSlotMask      := prediction.bits.callSlotMask
    slotTrajQueue(predictionPtr.value).sealPosition      := prediction.bits.endPosition
    slotTrajQueue(predictionPtr.value).s3Confirmed       := prediction.bits.s3Override
    slotTrajQueue(predictionPtr.value).partialRolledBack := false.B
  }

  private val s3PerfQueue = WireInit(perfQueue)
  when(io.fromBpu.meta.valid) {
    val s3BpuPtr = io.fromBpu.s3FtqPtr.value
    metaQueueRedirect(s3BpuPtr) := io.fromBpu.meta.bits.redirectMeta
    metaQueueResolve(s3BpuPtr)  := io.fromBpu.meta.bits.resolveMeta
    metaQueueCommit(s3BpuPtr)   := io.fromBpu.meta.bits.commitMeta
    when(!redirect.valid) {
      slotTrajQueue(s3BpuPtr).s3Confirmed := true.B
    }

    s3PerfQueue(s3BpuPtr).bpuPerf := io.fromBpu.perfMeta
    s3PerfQueue(s3BpuPtr).isCfi.foreach(_ := false.B)
    s3PerfQueue(s3BpuPtr).mispredict := false.B
  }

  // The entry sitting in s3 always leaves s3 in the next cycle, whether or not it overrides, and an override writes
  // its final prediction straight into Ftq instead of sending it around the Bpu pipeline again. So by the next cycle
  // it has passed the point of no return, and pnrPtr can be advanced past it.
  // A redirect resets pnrPtr along with the other pointers, see the redirect section below.
  when(io.fromBpu.meta.valid) {
    pnrPtr := io.fromBpu.s3FtqPtr + 1.U
  }

  // The entry in s3 can still be overridden, so pnrPtr must never have passed it. In steady state pnrPtr equals
  // s3FtqPtr, so this also catches pnrPtr being advanced too far.
  XSError(
    io.fromBpu.meta.valid && pnrPtr > io.fromBpu.s3FtqPtr,
    "pnrPtr passed the entry that is still in Bpu s3\n"
  )

  resolveQueue.io.bpuEnqueue    := bpuEnqueue
  resolveQueue.io.bpuEnqueuePtr := predictionPtr

  // --------------------------------------------------------------------------------
  // Interaction with ICache and IFU
  // --------------------------------------------------------------------------------
  // prefetch
  prefetchQueue.io.flush     := redirect.valid
  prefetchQueue.io.tcGrantPf := io.fromIfu.tcFeedback.grantPf
  (prefetchQueue.io.enqFromSw zip io.softPrefetch).foreach { case (qPort, ioPort) =>
    // qPort.ready is ignored, because we don't want to back-pressure load unit
    // any extra softPrefetch requests that out of prefetchQueue capacity is silently dropped
    qPort.valid := ioPort.valid
    qPort.bits  := ioPort.bits // NOTE this ":=" is overloaded, we cannot use qPort := ioPort on a whole
  }

  // SEMANTAGE Rev 4.0 Mode C Macro-Twig Shadow Prefetcher anchor, TC-512 adaptive ITLB gate & emission wiring
  private val predQuadDirMask = VecInit((0 until 4).map { g =>
    val lo = (g * FetchBlockInstNum) / 4
    val hi = ((g + 1) * FetchBlockInstNum) / 4 - 1
    prediction.bits.predDirMask(hi, lo).orR
  }).asUInt
  shadowPrefetcher.io.enable            := frontendParameters.bpuParameters.semantageParameters.EnableShadowPrefetcher.B
  shadowPrefetcher.io.flushRedirect     := redirect.valid
  shadowPrefetcher.io.tcFeedback        := io.fromIfu.tcFeedback
  shadowPrefetcher.io.anchor.valid      := (prediction.fire || bpuS2Redirect || bpuS3Redirect) && !redirect.valid
  shadowPrefetcher.io.anchor.isOverride := bpuS2Redirect || bpuS3Redirect
  shadowPrefetcher.io.anchor.startPc    := prediction.bits.startPc
  shadowPrefetcher.io.anchor.target     := prediction.bits.target
  shadowPrefetcher.io.anchor.taken      := prediction.bits.taken
  shadowPrefetcher.io.anchor.dirMask    := predQuadDirMask

  prefetchQueue.io.enqFromShadow.valid       := shadowPrefetcher.io.prefetchReq.valid && !redirect.valid
  prefetchQueue.io.enqFromShadow.bits.vAddr  := shadowPrefetcher.io.prefetchReq.bits.vAddr
  prefetchQueue.io.enqFromShadow.bits.source := shadowPrefetcher.io.prefetchReq.bits.source
  shadowPrefetcher.io.prefetchReq.ready      := prefetchQueue.io.enqFromShadow.ready && !redirect.valid

  // Phase 4 (Scheme A): Prefetch-side multi-segment sequencer matching coldSegIdx 1:1 for WayLookup lockstep
  private val pfSegIdx        = RegInit(0.U(2.W))
  private val pfEntry0        = entryQueue(pfPtr(0).value)
  private val pfEntry1        = entryQueue(pfPtr(1).value)
  private val pfEntry0IsMacro = pfEntry0.numSegs > 1.U
  private val pfEntry1IsMacro = pfEntry1.numSegs > 1.U
  private val pfSegEntry0     = WireInit(pfEntry0)
  when(pfEntry0IsMacro && (pfSegIdx =/= 0.U)) {
    pfSegEntry0.startPc     := Mux(pfSegIdx === 1.U, pfEntry0.seg1Pc, pfEntry0.seg2Pc)
    pfSegEntry0.endPosition := Mux(pfSegIdx === 1.U, pfEntry0.seg1EndPos, pfEntry0.seg2EndPos)
    pfSegEntry0.taken       := Mux(pfSegIdx === 1.U, pfEntry0.seg1Taken, pfEntry0.seg2Taken)
  }

  prefetchQueue.io.fdip.entries.zipWithIndex.foreach { case (qPort, i) =>
    if (i == 0) {
      qPort.bits  := pfSegEntry0
      qPort.valid := bpuPtr(0) > pfPtr(0) && !redirect.valid
    } else {
      qPort.bits  := pfEntry1
      qPort.valid := bpuPtr(0) > pfPtr(0) && !redirect.valid &&
        !pfEntry0IsMacro && !pfEntry1IsMacro && (pfSegIdx === 0.U) &&
        // to simplify ICache/Ifu bpuFlush logic, we ask the second fetch block to be flushed within Ftq,
        // so it must have passed the point of no return (override).
        // The first one may still be overridden, ICache/Ifu can flush it themselves.
        // bpu -> | fb4 | fb3 | fb2 | fb1 | fb0 | -> prefetch
        //        bpuPtr             pnrPtr      pfPtr
        passedPnr(pfPtr(i)) &&
        // and they cannot have known exception or pending satp flush, or we may mark them on the wrong fetch block
        !(hasBackendFlag && (backendFlagPtr === pfPtr(0) || backendFlagPtr === pfPtr(1)))
    }
  }
  prefetchQueue.io.fdip.distance := distanceBetween(pfPtr(0), fetchPtr(0))

  private val tcFastConsume    = io.fromIfu.tcFeedback.tcFastConsume && !redirect.valid
  private val tcFastConsumeTwo = io.fromIfu.tcFeedback.tcFastConsumeTwo && tcFastConsume
  private val tcTargetPfPtr    = Mux(tcFastConsumeTwo, fetchPtr(2), fetchPtr(1))
  private val tcConsumeLastPtr = Mux(tcFastConsumeTwo, fetchPtr(1), fetchPtr(0))

  private val pfAdvancingFdip  = io.toICache.toPrefetch.fire && (prefetchQueue.io.deq.bits.numFdip =/= 0.U)
  private val pfStayingOnMacro = pfAdvancingFdip && pfEntry0IsMacro && ((pfSegIdx + 1.U) < pfEntry0.numSegs)
  private val nextPfPtr        = Mux(pfStayingOnMacro, pfPtr(0), pfPtr + prefetchQueue.io.deq.bits.numFdip)
  private val nextPfSeg        = Mux(pfStayingOnMacro, pfSegIdx + 1.U, 0.U(2.W))

  when(pfAdvancingFdip) {
    when(tcFastConsume && (nextPfPtr <= tcConsumeLastPtr)) {
      pfPtr    := tcTargetPfPtr
      pfSegIdx := 0.U
    }.otherwise {
      pfPtr    := nextPfPtr
      pfSegIdx := nextPfSeg
    }
  }.elsewhen(tcFastConsume && (pfPtr(0) <= tcConsumeLastPtr)) {
    pfPtr    := tcTargetPfPtr
    pfSegIdx := 0.U
  }

  io.toICache.toPrefetch.valid := prefetchQueue.io.deq.valid
  (io.toICache.toPrefetch.bits.req zip prefetchQueue.io.deq.bits.req).zipWithIndex.foreach { case ((req, deq), i) =>
    req.startVAddr    := deq.startVAddr
    req.nextLineVAddr := deq.nextLineVAddr
    req.vSetIdx       := deq.vSetIdx
    req.isCrossLine   := deq.isCrossLine
    req.ftqIdx        := pfPtr(i)
    if (i == 0) {
      req.backendException := Mux(backendFlagPtr === pfPtr(0), backendException, ExceptionType.None)
    } else { // we can do 2-prefetch only when !hasBackendFlag, so setting backendException on i != 0 is useless
      req.backendException := ExceptionType.None
    }
    req.source := deq.source
  }
  io.toICache.toPrefetch.bits.twoPrefetchCase := prefetchQueue.io.deq.bits.twoPrefetchCase

  prefetchQueue.io.deq.ready := io.toICache.toPrefetch.ready

  // Phase 4 (Scheme A): Cold-path multi-segment ICache fetch sequencer (TC misses on 2/3-Taken Macro-Blocks)
  private val coldSegIdx        = RegInit(0.U(2.W))
  private val coldEntry0        = entryQueue(fetchPtr(0).value)
  private val coldEntry1        = entryQueue(fetchPtr(1).value)
  private val coldEntry0IsMacro = coldEntry0.numSegs > 1.U
  private val coldEntry1IsMacro = coldEntry1.numSegs > 1.U
  private val coldSegEntry0     = WireInit(coldEntry0)
  when(coldEntry0IsMacro && (coldSegIdx =/= 0.U)) {
    coldSegEntry0.startPc     := Mux(coldSegIdx === 1.U, coldEntry0.seg1Pc, coldEntry0.seg2Pc)
    coldSegEntry0.endPosition := Mux(coldSegIdx === 1.U, coldEntry0.seg1EndPos, coldEntry0.seg2EndPos)
    coldSegEntry0.taken       := Mux(coldSegIdx === 1.U, coldEntry0.seg1Taken, coldEntry0.seg2Taken)
  }

  // fetch
  private val fetchReq = VecInit(
    Wire(new FtqFetchReq).fromFtqEntry(coldSegEntry0),
    Wire(new FtqFetchReq).fromFtqEntry(coldEntry1)
  )

  // as in 2-prefetch, the second fetch block must have passed the point of no return
  private val rawTwoFetchValid = passedPnr(fetchPtr(1)) &&
    !coldEntry0IsMacro && !coldEntry1IsMacro && (coldSegIdx === 0.U) &&
    (fetchReq(0).size +& fetchReq(1).size) <= FetchBlockInstNum.U && // the unit of fetchReq size is half-word
    fetchReq(0).vPageNumber === fetchReq(1).vPageNumber &&
    !(hasBackendFlag && (backendFlagPtr === fetchPtr(0) || backendFlagPtr === fetchPtr(1)))

  io.toICache.toMainPipe.valid := bpuPtr(0) > fetchPtr(0) && !redirect.valid &&
    distanceBetween(fetchPtr(0), commitPtr(0)) < (FtqSize - 1).U
  io.toICache.toMainPipe.bits.req.zipWithIndex.foreach { case (req, i) =>
    req.valid         := (if (i == 0) true.B else rawTwoFetchValid)
    req.startVAddr    := fetchReq(i).startVAddr
    req.nextLineVAddr := fetchReq(i).nextLineVAddr
    req.taken         := fetchReq(i).taken
    req.endPosition   := fetchReq(i).endPosition
    req.bankSel       := fetchReq(i).bankSel
    req.ftqIdx        := fetchPtr(i)
    req.vSetIdx       := fetchReq(i).vSetIdx
    if (i == 0) {
      req.hasBackendException := backendFlagPtr === fetchPtr(i) && backendException.hasException
      req.hasSatpFlush        := backendFlagPtr === fetchPtr(i) && hasSatpFlush
    } else {
      // similar to 2-prefetch, setting these flags on i != 0 is useless, ICache/Ifu cannot handle them
      req.hasBackendException := false.B
      req.hasSatpFlush        := false.B
    }
  }

  // Phase 3.3 / 4: Expose FTQ fetchPtr(0..5) peek + rawTwoFetchValid + Macro metadata for 3.0 GHz TC Fast Path
  io.toIfu.tcPeek.rawTwoFetchValid := rawTwoFetchValid
  io.toIfu.tcPeek.req.zipWithIndex.foreach { case (peek, i) =>
    val ptr   = fetchPtr(0) + i.U
    val entry = entryQueue(ptr.value)
    val req   = Wire(new FtqFetchReq).fromFtqEntry(entry)
    peek.valid := bpuPtr(0) > ptr && !redirect.valid &&
      distanceBetween(ptr, commitPtr(0)) < (FtqSize - 1).U &&
      (if (i == 0) coldSegIdx === 0.U else true.B)
    peek.startVAddr          := req.startVAddr
    peek.taken               := req.taken
    peek.endOffset           := getFtqOffset(req.startVAddr, req.endPosition)
    peek.ftqIdx              := ptr
    peek.numSegs             := entry.numSegs
    peek.macroHash           := macroHashQueue(ptr.value)
    peek.seg1Pc              := entry.seg1Pc
    peek.seg2Pc              := entry.seg2Pc
    peek.hasBackendException := backendFlagPtr === ptr && backendException.hasException
    peek.hasSatpFlush        := backendFlagPtr === ptr && hasSatpFlush
  }

  io.toIfu.macroMetaWrite.valid     := (prediction.fire || bpuS2Redirect || bpuS3Redirect) && !redirect.valid
  io.toIfu.macroMetaWrite.ftqIdx    := predictionPtr.value
  io.toIfu.macroMetaWrite.numSegs   := prediction.bits.numSegs
  io.toIfu.macroMetaWrite.macroHash := prediction.bits.macroHash

  when(io.toICache.toMainPipe.fire) {
    when(coldEntry0IsMacro && ((coldSegIdx + 1.U) < coldEntry0.numSegs)) {
      coldSegIdx := coldSegIdx + 1.U
    }.otherwise {
      coldSegIdx := 0.U
      fetchPtr   := Mux(io.fromICache.fromMainPipe.realTwoFetchValid, fetchPtr + 2.U, fetchPtr + 1.U)
    }
  }.elsewhen(tcFastConsume) {
    coldSegIdx := 0.U
    fetchPtr   := Mux(tcFastConsumeTwo, fetchPtr + 2.U, fetchPtr + 1.U)
  }

  // bpu override fetch/pf ptr
  for (stage <- 2 to 3) {
    val redirect = if (stage == 2) prediction.bits.s2Override else prediction.bits.s3Override
    val ftqIdx   = if (stage == 2) io.fromBpu.s2FtqPtr else io.fromBpu.s3FtqPtr

    io.toICache.flushFromBpu.stage(stage).valid := redirect
    io.toICache.flushFromBpu.stage(stage).bits  := ftqIdx
    io.toIfu.flushFromBpu.stage(stage).valid    := redirect
    io.toIfu.flushFromBpu.stage(stage).bits     := ftqIdx

    when(redirect) {
      when(pfPtr >= ftqIdx) {
        pfPtr    := ftqIdx
        pfSegIdx := 0.U
      }
      when(fetchPtr >= ftqIdx) {
        fetchPtr   := ftqIdx
        coldSegIdx := 0.U
      }
    }
  }

  // --------------------------------------------------------------------------------
  // Interaction with backend (strictly 1W pcMem write port)
  // --------------------------------------------------------------------------------

  io.toBackend.wen     := (prediction.fire || bpuS2Redirect || bpuS3Redirect) && !redirect.valid
  io.toBackend.ftqIdx  := predictionPtr.value
  io.toBackend.startPc := prediction.bits.startPc
  io.toBackend.numSegs := prediction.bits.numSegs
  io.toBackend.seg1Pc  := prediction.bits.seg1Pc
  io.toBackend.seg2Pc  := prediction.bits.seg2Pc

  // --------------------------------------------------------------------------------
  // Redirect from backend and IFU
  // --------------------------------------------------------------------------------

  // SEMANTAGE Intra-Block Slot-Level Partial Rollback on Backend Branch Misprediction (with NOS CRCU v2 Prefix-CALL Replay)
  private val redFtqIdx = backendRedirect.bits.ftqIdx.value
  private val redSlotPos = getAlignedPosition(
    GuardedPcInit(backendRedirect.bits.pc),
    backendRedirect.bits.ftqOffset
  )._1
  private val redLowerSlotMask =
    Mux(redSlotPos === 0.U, 0.U(FetchBlockInstNum.W), UIntToMask(redSlotPos, FetchBlockInstNum))
  private val redPreservedSlots = slotTrajQueue(redFtqIdx).condSlotMask & redLowerSlotMask
  private val redPreservedCalls = slotTrajQueue(redFtqIdx).callSlotMask & redLowerSlotMask
  private val redFirstCallPos   = PriorityEncoder(redPreservedCalls)
  private val redCallBrPc       = getCfiPcFromPosition(entryQueue(redFtqIdx).startPc, redFirstCallPos).unGuard
  private val redDoPartialRollback =
    backendRedirect.valid && backendRedirect.bits.isMisPred && enableFtqPartialRollback &&
      (entryQueue(redFtqIdx).numSegs <= 1.U) &&
      (redPreservedSlots.orR || redPreservedCalls.orR)

  when(redDoPartialRollback) {
    val redPosOH = UIntToOH(redSlotPos, FetchBlockInstNum)
    slotTrajQueue(redFtqIdx).sealPosition := redSlotPos
    slotTrajQueue(redFtqIdx).condSlotMask := (slotTrajQueue(redFtqIdx).condSlotMask & redLowerSlotMask) |
      Mux(backendRedirect.bits.attribute.isConditional, redPosOH, 0.U)
    slotTrajQueue(redFtqIdx).predDirMask := (slotTrajQueue(redFtqIdx).predDirMask & redLowerSlotMask) |
      Mux(backendRedirect.bits.taken && backendRedirect.bits.attribute.isConditional, redPosOH, 0.U)
    slotTrajQueue(redFtqIdx).callSlotMask := (slotTrajQueue(redFtqIdx).callSlotMask & redLowerSlotMask) |
      Mux(
        backendRedirect.bits.taken && backendRedirect.bits.attribute.hasPush && !backendRedirect.bits.attribute.hasPop,
        redPosOH,
        0.U
      )
    slotTrajQueue(redFtqIdx).partialRolledBack := true.B
  }

  io.toICache.redirectFlush := redirect.valid
  when(redirect.valid) {
    val newFtqIdx = redirect.bits.newFtqIdx // redirect.newFtqIdx is a def, make it a val here to prevent dup logic
    Seq(bpuPtr, pfPtr, fetchPtr).foreach(_ := newFtqIdx)
    pfSegIdx   := 0.U
    coldSegIdx := 0.U
    // nothing from newFtqIdx on has been written yet, so everything before it has passed the point of no return.
    // This is assigned after the s3 update above, so a redirect wins over it, as it does for the other pointers.
    pnrPtr := newFtqIdx
  }

  io.toIfu.redirect.valid := backendRedirect.valid
  // TODO: only valid should be needed
  io.toIfu.redirect.bits := DontCare

  private val isPredecFalseHit =
    ifuRedirect.valid && !backendRedirect.valid && !ifuRedirect.bits.taken &&
      entryQueue(ifuRedirect.bits.ftqIdx.value).taken

  io.toBpu.redirect.valid          := redirect.valid
  io.toBpu.redirect.bits.cfiPc     := getCfiPcFromOffset(GuardedPcInit(redirect.bits.pc), redirect.bits.ftqOffset)
  io.toBpu.redirect.bits.target    := redirect.bits.target
  io.toBpu.redirect.bits.taken     := redirect.bits.taken
  io.toBpu.redirect.bits.attribute := redirect.bits.attribute
  io.toBpu.redirect.bits.meta      := RegNext(metaQueueRedirect(redirectFtqIdxInAdvance.value))
  io.toBpu.redirectFromIFU         := ifuRedirect.valid
  io.toBpu.predecFalseHit.valid    := isPredecFalseHit
  io.toBpu.predecFalseHit.bits     := entryQueue(ifuRedirect.bits.ftqIdx.value).startPc.unGuard
  io.toBpu.partialRollbackHasCall  := redDoPartialRollback && redPreservedCalls.orR
  io.toBpu.partialCallBrPc         := redCallBrPc
  io.toBpu.partialCallRetPc        := PcInit(redCallBrPc.toUInt + 4.U)
  private val beMacroMispred    = backendRedirect.valid && backendRedirect.bits.isMisPred && (entryQueue(redFtqIdx).numSegs > 1.U)
  private val ifuMacroMispred   = ifuRedirect.valid && !backendRedirect.valid && (entryQueue(ifuRedirect.bits.ftqIdx.value).numSegs > 1.U)
  private val ifuMacroReject    = io.fromIfu.tcFeedback.macroRejectValid && !redirect.valid
  io.toBpu.macroMispred.valid  := beMacroMispred || ifuMacroMispred || ifuMacroReject
  io.toBpu.macroMispred.seg0Pc := MuxCase(
    entryQueue(io.fromIfu.tcFeedback.macroRejectFtqIdx).startPc,
    Seq(
      beMacroMispred  -> entryQueue(redFtqIdx).startPc,
      ifuMacroMispred -> entryQueue(ifuRedirect.bits.ftqIdx.value).startPc
    )
  )

  resolveQueue.io.backendRedirect    := backendRedirect.valid
  resolveQueue.io.backendRedirectPtr := backendRedirect.bits.ftqIdx

  // --------------------------------------------------------------------------------
  // Resolve and train BPU
  // --------------------------------------------------------------------------------

  resolveQueue.io.backendResolve.zip(io.fromBackend.resolve).foreach { case (dst, src) =>
    val isMacroNonSeg0 = (entryQueue(src.bits.ftqIdx.value).numSegs > 1.U) && src.bits.ftqOffset(4)
    dst.valid := src.valid && !isMacroNonSeg0
    dst.bits  := src.bits
  }
  resolveQueue.io.ifuResolve     := ifuResolve

  private val trainCache      = RegInit(0.U.asTypeOf(Valid(new BpuTrain)))
  private val trainIndexCache = RegInit(0.U.asTypeOf(new FtqPtr))

  resolveQueue.io.bpuTrain.ready := !trainCache.valid || io.toBpu.train.fire

  private val flushTrainCache =
    backendRedirect.valid && trainCache.valid && trainIndexCache > backendRedirect.bits.ftqIdx

  private val trainBranches      = resolveQueue.io.bpuTrain.bits.branches
  private val trainCompareMatrix = CompareMatrix(VecInit(trainBranches.map(_.bits.cfiPosition)))
  // All branches after the first mispredicted branch must not update the predictors.
  private val trainFirstMispredictMask = trainCompareMatrix.getLowerElementMask(
    VecInit(trainBranches.map(b => b.valid && b.bits.mispredict))
  )

  private val shadowTrainNeedFlush =
    backendRedirect.valid && resolveQueue.io.bpuTrain.bits.ftqIdx > backendRedirect.bits.ftqIdx ||
      RegNext(backendRedirect.valid) && resolveQueue.io.bpuTrain.bits.ftqIdx > RegNext(backendRedirect.bits.ftqIdx)
  private val shadowTrainValidBranches = VecInit(trainBranches.zip(trainFirstMispredictMask).map {
    case (b, m) => b.valid && m
  })
  private val shadowTrainCondBranches = VecInit(trainBranches.zip(shadowTrainValidBranches).map {
    case (b, v) => v && b.bits.attribute.isConditional
  })
  private val shadowTrainTakenBranches = VecInit(trainBranches.zip(shadowTrainValidBranches).map {
    case (b, v) => v && b.bits.taken
  })
  private val shadowTrainHasTaken = shadowTrainTakenBranches.asUInt.orR
  private val shadowTrainTakenBr  = PriorityMux(shadowTrainTakenBranches.zip(trainBranches.map(_.bits)))
  private val shadowTrainCondCnt  = PopCount(shadowTrainCondBranches)
  private val shadowTrainQuadDir  = VecInit((0 until 4).map { g =>
    VecInit(trainBranches.zip(shadowTrainCondBranches).map { case (b, isCond) =>
      isCond && b.bits.taken && (b.bits.cfiPosition(CfiPositionWidth - 1, CfiPositionWidth - 2) === g.U)
    }).asUInt.orR
  }).asUInt
  private val shadowResolveTrainValid = resolveQueue.io.bpuTrain.fire && !shadowTrainNeedFlush

  when(flushTrainCache) {
    trainCache.valid := false.B
  }.elsewhen(resolveQueue.io.bpuTrain.fire) {
    // Due to timing considerations, resolve queue does not flush resolves in the first cycle of a redirect. As a
    // result, these resolves may be enqueued and flushed in the next cycle. However, they may also be dequeued in the
    // next cycle without being flushed in time. Therefore, the redirect is propagated one cycle later here to prevent
    // this case.
    val needFlush = shadowTrainNeedFlush

    trainCache.valid     := !needFlush
    trainCache.bits.meta := metaQueueResolve(resolveQueue.io.bpuTrain.bits.ftqIdx.value)
    trainCache.bits.startPcVec.foreach { dup =>
      dup.zipWithIndex.foreach { case (startPc, i) =>
        if (i == 0)
          startPc := resolveQueue.io.bpuTrain.bits.startPc // do not align startPcVec.head
        else
          startPc := getAlignedPc(resolveQueue.io.bpuTrain.bits.startPc + (i << FetchBlockAlignWidth).U)
      }
    }
    trainCache.bits.branches.zip(trainBranches).zip(trainFirstMispredictMask).foreach {
      case ((cachedBranch, branch), mask) =>
        cachedBranch.bits  := branch.bits
        cachedBranch.valid := branch.valid && mask
    }
    trainCache.bits.perfMeta     := perfQueue(resolveQueue.io.bpuTrain.bits.ftqIdx.value).bpuPerf
    trainCache.bits.debug_source := resolveQueue.io.bpuTrain.bits.debug_source
    trainIndexCache              := resolveQueue.io.bpuTrain.bits.ftqIdx
  }.elsewhen(io.toBpu.train.fire) {
    trainCache.valid := false.B
  }

  io.toBpu.train.valid := trainCache.valid && !flushTrainCache
  io.toBpu.train.bits  := trainCache.bits
  io.toBpu.trainFtqIdx := trainIndexCache.value

  // default next state receives s3 prediction meta
  perfQueue := s3PerfQueue

  // resolve override next state
  private val lastPerfMetas = Wire(Vec(backendParams.BrhCnt, new PerfMeta))
  io.fromBackend.resolve.zipWithIndex.foreach { case (branch, i) =>
    val ftqIdx = branch.bits.ftqIdx.value
    val lastPerfMeta = WireInit(MuxCase(
      s3PerfQueue(ftqIdx),
      (0 until i).reverse.map { j =>
        val prevBranch = io.fromBackend.resolve(j)
        (prevBranch.valid && prevBranch.bits.ftqIdx.value === ftqIdx) -> lastPerfMetas(j)
      }
    ))
    val curPerfMeta = WireInit(lastPerfMeta)

    val isMacroNonSeg0 = (entryQueue(ftqIdx).numSegs > 1.U) && branch.bits.ftqOffset(4)
    when(branch.valid && !isMacroNonSeg0) {
      val newBranchInfo = Wire(new BranchInfo)
      newBranchInfo.fromResolve(branch.bits)

      val curOH     = UIntToOH(newBranchInfo.cfiPosition, FetchBlockInstNum)
      val validMask = UIntToMask(newBranchInfo.cfiPosition +& 1.U, FetchBlockInstNum)
      val beforeKnownMispredict =
        Mux(
          lastPerfMeta.mispredict,
          newBranchInfo.cfiPosition < lastPerfMeta.mispredictBranchInfo.cfiPosition,
          true.B
        )

      when(beforeKnownMispredict) {
        curPerfMeta.isCfi := (lastPerfMeta.isCfi.asUInt | curOH).asBools
        curPerfMeta.cfiAttr := VecInit(lastPerfMeta.cfiAttr.zipWithIndex.map { case (attr, idx) =>
          Mux(curOH(idx), newBranchInfo.attribute, attr)
        })
        when(branch.bits.mispredict) {
          curPerfMeta.mispredict           := true.B
          curPerfMeta.mispredictBranchInfo := newBranchInfo
          curPerfMeta.isCfi                := ((lastPerfMeta.isCfi.asUInt | curOH) & validMask).asBools
        }
      }
      perfQueue(ftqIdx) := curPerfMeta
    }
    lastPerfMetas(i) := curPerfMeta
  }

  // --------------------------------------------------------------------------------
  // Commit and train BPU & Mode C Shadow Prefetcher Full-Edge Graph Learning
  // --------------------------------------------------------------------------------

  // Backend may send commit for on entry multiple times, but the entry is actually committed when it is committed for
  // the first time. The rest of the commits can be ignored.
  private val robCommitPtr = DataHoldBypass(
    io.fromBackend.commit.bits,
    FtqPtr(true.B, (FtqSize - 1).U),
    io.fromBackend.commit.valid
  )
  private val commit = commitPtr <= robCommitPtr
  when(commit) {
    commitPtr := commitPtr + 1.U
  }

  when(redirect.valid) {
    metaQueueCommit(redirect.bits.ftqIdx.value).attribute.rasAction := redirect.bits.attribute.rasAction
  }

  io.toBpu.commit.valid     := commit
  io.toBpu.commit.bits.meta := metaQueueCommit(commitPtr(0).value)

  // Phase 4 (Scheme A): Architectural commit-stream 2/3-Taken Macro-Block chain builder
  // Excludes self-loops (handled at 2.00 blk/cyc by Same-PC 2x TC Replay with exact TAGE+Loop accuracy)
  // and enforces exact PC continuity across segments.
  private val mcLen        = RegInit(0.U(2.W))
  private val mcSeg0Pc     = RegInit(GuardedPcInit(0.U(GuardedVAddrBits.W)))
  private val mcSeg0EndPos = RegInit(0.U(CfiPositionWidth.W))
  private val mcSeg1Pc     = RegInit(GuardedPcInit(0.U(GuardedVAddrBits.W)))
  private val mcSeg1EndPos = RegInit(0.U(CfiPositionWidth.W))
  private val mcSeg1IsCond = RegInit(false.B)
  private val mcExpectedPc = RegInit(GuardedPcInit(0.U(GuardedVAddrBits.W)))

  private val c0Entry     = entryQueue(commitPtr(0).value)
  private val c0Attr      = metaQueueCommit(commitPtr(0).value).attribute
  private val c0Off       = getFtqOffset(c0Entry.startPc.unGuard, c0Entry.endPosition)
  private val c0HasNext   = bpuPtr(0) > commitPtr(1)
  private val c0NextPc    = entryQueue(commitPtr(1).value).startPc
  private val c0CondMask  = slotTrajQueue(commitPtr(0).value).condSlotMask
  // Phase 4fix4: seg1/seg2 allow either (a) unconditional direct JAL with 0 cond branches (4-commit fast-track),
  // or (b) pure single-cond taken branch (PopCount(condSlotMask) <= 1) with exact GHR sync in CommonHR+MiniTAGE
  // and 15-commit saturated conf + sticky mispred ban in MacroBtb.
  private val c0Seg0Chainable = commit && (c0Entry.numSegs <= 1.U) && c0Entry.taken &&
    !c0Attr.isCall && !c0Attr.isReturn && !c0Attr.isIndirect && !perfQueue(commitPtr(0).value).mispredict
  private val c0TailDirect    = c0Seg0Chainable && c0Attr.isDirect && !c0Attr.isConditional && (c0CondMask === 0.U)
  private val c0TailPureCond  = c0Seg0Chainable && c0Attr.isConditional && (PopCount(c0CondMask) <= 1.U)
  private val c0TailChainable = c0TailDirect || c0TailPureCond
  private val c0ContOk  = c0Entry.startPc.unGuard === mcExpectedPc.unGuard
  private val c0IsSelf1 = c0Entry.startPc.unGuard === mcSeg0Pc.unGuard
  private val c0IsSelf2 = (c0Entry.startPc.unGuard === mcSeg1Pc.unGuard) || (c0Entry.startPc.unGuard === mcSeg0Pc.unGuard)

  io.toBpu.macroTrain.valid       := false.B
  io.toBpu.macroTrain.numSegs     := 2.U
  io.toBpu.macroTrain.seg0Pc      := mcSeg0Pc
  io.toBpu.macroTrain.seg0EndPos  := mcSeg0EndPos
  io.toBpu.macroTrain.seg1Pc      := mcSeg1Pc
  io.toBpu.macroTrain.seg1EndPos  := mcSeg1EndPos
  io.toBpu.macroTrain.seg1IsCond  := mcSeg1IsCond
  io.toBpu.macroTrain.seg2Pc      := c0Entry.startPc
  io.toBpu.macroTrain.seg2EndPos  := c0Entry.endPosition
  io.toBpu.macroTrain.seg2IsCond  := false.B
  io.toBpu.macroTrain.finalTarget := c0NextPc

  when(commit) {
    when(c0Seg0Chainable && c0HasNext) {
      when(mcLen === 0.U) {
        when(c0Off < 16.U) {
          mcLen        := 1.U
          mcSeg0Pc     := c0Entry.startPc
          mcSeg0EndPos := c0Entry.endPosition
          mcExpectedPc := c0NextPc
        }
      }.elsewhen(mcLen === 1.U) {
        when(c0TailChainable && c0ContOk && !c0IsSelf1 && (c0Off < 8.U)) {
          mcLen        := 2.U
          mcSeg1Pc     := c0Entry.startPc
          mcSeg1EndPos := c0Entry.endPosition
          mcSeg1IsCond := c0Attr.isConditional
          mcExpectedPc := c0NextPc
        }.elsewhen(c0TailChainable && c0ContOk && !c0IsSelf1 && (c0Off < 16.U)) {
          io.toBpu.macroTrain.valid       := true.B
          io.toBpu.macroTrain.numSegs     := 2.U
          io.toBpu.macroTrain.seg1Pc      := c0Entry.startPc
          io.toBpu.macroTrain.seg1EndPos  := c0Entry.endPosition
          io.toBpu.macroTrain.seg1IsCond  := c0Attr.isConditional
          io.toBpu.macroTrain.seg2IsCond  := false.B
          io.toBpu.macroTrain.finalTarget := c0NextPc
          mcLen                           := 0.U
        }.elsewhen(c0Off < 16.U) {
          mcLen        := 1.U
          mcSeg0Pc     := c0Entry.startPc
          mcSeg0EndPos := c0Entry.endPosition
          mcExpectedPc := c0NextPc
        }.otherwise {
          mcLen := 0.U
        }
      }.otherwise { // mcLen === 2.U
        when(c0TailChainable && c0ContOk && !c0IsSelf2 && (c0Off < 8.U)) {
          io.toBpu.macroTrain.valid       := true.B
          io.toBpu.macroTrain.numSegs     := 3.U
          io.toBpu.macroTrain.seg1IsCond  := mcSeg1IsCond
          io.toBpu.macroTrain.seg2Pc      := c0Entry.startPc
          io.toBpu.macroTrain.seg2EndPos  := c0Entry.endPosition
          io.toBpu.macroTrain.seg2IsCond  := c0Attr.isConditional
          io.toBpu.macroTrain.finalTarget := c0NextPc
          mcLen                           := 0.U
        }.otherwise {
          when(c0ContOk) {
            io.toBpu.macroTrain.valid       := true.B
            io.toBpu.macroTrain.numSegs     := 2.U
            io.toBpu.macroTrain.seg1IsCond  := mcSeg1IsCond
            io.toBpu.macroTrain.seg2IsCond  := false.B
            io.toBpu.macroTrain.finalTarget := c0Entry.startPc
          }
          when(c0Off < 16.U) {
            mcLen        := 1.U
            mcSeg0Pc     := c0Entry.startPc
            mcSeg0EndPos := c0Entry.endPosition
            mcExpectedPc := c0NextPc
          }.otherwise {
            mcLen := 0.U
          }
        }
      }
    }.otherwise {
      when((mcLen === 2.U) && c0ContOk) {
        io.toBpu.macroTrain.valid       := true.B
        io.toBpu.macroTrain.numSegs     := 2.U
        io.toBpu.macroTrain.seg1IsCond  := mcSeg1IsCond
        io.toBpu.macroTrain.seg2IsCond  := false.B
        io.toBpu.macroTrain.finalTarget := c0Entry.startPc
      }
      mcLen := 0.U
    }
  }

  // Mode C DirectSynapse + LeanFork Topology Learning:
  // Priority 1: ResolveQueue branch train; Priority 2: Architectural commitPtr(0)->commitPtr(1) transition
  // (captures CALL, JAL, RET, and 64B sequential cross-line transitions filtered out by ResolveQueue)
  private val shadowCommitTrainValid = commit && (bpuPtr(0) > commitPtr(1)) && !redirect.valid
  private val shadowCommitTraj       = slotTrajQueue(commitPtr(0).value)
  private val shadowCommitCondCnt    = PopCount(shadowCommitTraj.condSlotMask)
  private val shadowCommitQuadDir = VecInit((0 until 4).map { g =>
    val lo = (g * FetchBlockInstNum) / 4
    val hi = ((g + 1) * FetchBlockInstNum) / 4 - 1
    shadowCommitTraj.predDirMask(hi, lo).orR
  }).asUInt
  private val shadowCommitAttr = metaQueueCommit(commitPtr(0).value).attribute
  private val shadowCommitExitType = Mux(
    !entryQueue(commitPtr(0).value).taken,
    0.U(2.W),
    Mux(
      shadowCommitAttr.isConditional,
      1.U(2.W),
      Mux(shadowCommitAttr.isDirect, 2.U(2.W), 3.U(2.W))
    )
  )

  shadowPrefetcher.io.train.valid := shadowResolveTrainValid || shadowCommitTrainValid
  shadowPrefetcher.io.train.startPc := Mux(
    shadowResolveTrainValid,
    resolveQueue.io.bpuTrain.bits.startPc,
    entryQueue(commitPtr(0).value).startPc.unGuard
  )
  shadowPrefetcher.io.train.nextPc := Mux(
    shadowResolveTrainValid,
    Mux(
      shadowTrainHasTaken,
      shadowTrainTakenBr.target,
      PcInit(resolveQueue.io.bpuTrain.bits.startPc.toUInt + (FetchBlockInstNum * 2).U)
    ),
    entryQueue(commitPtr(1).value).startPc.unGuard
  )
  shadowPrefetcher.io.train.condCount := Mux(
    shadowResolveTrainValid,
    Mux(shadowTrainCondCnt > 3.U, 3.U(2.W), shadowTrainCondCnt(1, 0)),
    Mux(shadowCommitCondCnt > 3.U, 3.U(2.W), shadowCommitCondCnt(1, 0))
  )
  shadowPrefetcher.io.train.dirMask := Mux(shadowResolveTrainValid, shadowTrainQuadDir, shadowCommitQuadDir)
  shadowPrefetcher.io.train.exitType := Mux(
    shadowResolveTrainValid,
    Mux(
      !shadowTrainHasTaken,
      0.U(2.W),
      Mux(
        shadowTrainTakenBr.attribute.isConditional,
        1.U(2.W),
        Mux(shadowTrainTakenBr.attribute.isDirect, 2.U(2.W), 3.U(2.W))
      )
    ),
    shadowCommitExitType
  )

  // --------------------------------------------------------------------------------
  // Performance monitoring
  // --------------------------------------------------------------------------------

  // Topdown analysis
  io.backendRedirectTopdown.backendRedirect         := backendRedirect.valid
  io.backendRedirectTopdown.controlFlowRedirect     := backendRedirect.bits.debugIsCtrl
  io.backendRedirectTopdown.memoryViolationRedirect := backendRedirect.bits.debugIsMemVio

  io.backendRedirectTopdown.btbMissBubble    := false.B // TODO: add more info to distinguish
  io.backendRedirectTopdown.tageMissBubble   := backendRedirect.bits.attribute.isConditional
  io.backendRedirectTopdown.scMissBubble     := false.B // TODO: add SC info
  io.backendRedirectTopdown.ittageMissBubble := backendRedirect.bits.attribute.needIttage
  io.backendRedirectTopdown.rasMissBubble    := backendRedirect.bits.attribute.isReturn

  private val topdownStage = RegInit(0.U.asTypeOf(new FrontendTopDownBundle))
  // only driven by clock, not valid-ready
  topdownStage := io.fromBpu.topdownReasons
  topdownStage.backendRedirectOverride(io.backendRedirectTopdown)
  io.toIfu.topdownInfo := topdownStage

  when(!(distanceBetween(bpuPtr(0), commitPtr(0)) < FtqSize.U)) {
    topdownStage.reasons(TopDownCounters.FtqFullStall.id) := true.B
  }.elsewhen(
    !(distanceBetween(bpuPtr(0), fetchPtr(0)) < PrefetchDepth.U && bpTrainStallCnt < BpTrainStallLimit.U)
  ) {
    topdownStage.reasons(TopDownCounters.FtqUpdateBubble.id) := true.B
  }

  // Hardware performance monitors
  val perfEvents: Seq[(String, UInt)] = Seq()
  generatePerfEvent()

  // XSPerfCounters
  private val redirectCfiOffset = getAlignedPosition(
    GuardedPcInit(redirect.bits.pc),
    redirect.bits.ftqOffset
  )._1
  private val redirectPerfMeta = perfQueue(backendRedirect.bits.ftqIdx.value).bpuPerf
  private val commitPerfMeta   = perfQueue(commitPtr(0).value)

  XSPerfSeqAccumulate(
    "squash_cycles_bp_wrong_redirect",
    backendRedirect.valid && backendRedirect.bits.isMisPred,
    Seq(
      ("wrong_taken", redirect.bits.taken =/= redirectPerfMeta.bpPred.taken),
      ("wrong_position", redirectCfiOffset =/= redirectPerfMeta.bpPred.cfiPosition),
      ("wrong_attribute", !(redirect.bits.attribute === redirectPerfMeta.bpPred.attribute)),
      ("wrong_target", redirect.bits.target =/= redirectPerfMeta.bpPred.target.toUInt)
    ),
    withPriority = true
  )

  XSPerfSeqAccumulate(
    "squash_cycles_bp_wrong_redirect_wrong_target",
    backendRedirect.valid && backendRedirect.bits.isMisPred &&
      redirect.bits.taken === redirectPerfMeta.bpPred.taken &&
      redirectCfiOffset === redirectPerfMeta.bpPred.cfiPosition &&
      redirect.bits.attribute === redirectPerfMeta.bpPred.attribute &&
      redirect.bits.target =/= redirectPerfMeta.bpPred.target.toUInt,
    Seq(
      ("conditional", redirect.bits.attribute.isConditional),
      ("direct", redirect.bits.attribute.isDirect),
      ("indirect", redirect.bits.attribute.isIndirect),
      ("indirect_ret_call", redirect.bits.attribute.isReturnAndCall && redirect.bits.attribute.isIndirect)
    )
  )

  private val perf_mispredS1SourceVec = BpuPredictionSource.Stage1.getValidSeq(redirectPerfMeta.bpSource.s1Source)
  private val perf_mispredS2SourceVec = BpuPredictionSource.Stage2.getValidSeq(redirectPerfMeta.bpSource.s2Source)
  private val perf_mispredS3SourceVec = BpuPredictionSource.Stage3.getValidSeq(redirectPerfMeta.bpSource.s3Source)

  XSPerfSeqAccumulate(
    "resolve_branch_mispredicts_s1_source",
    backendRedirect.valid && backendRedirect.bits.isMisPred &&
      !redirectPerfMeta.bpSource.s2Override && !redirectPerfMeta.bpSource.s3Override,
    perf_mispredS1SourceVec
  )

  XSPerfSeqAccumulate(
    "resolve_branch_mispredicts_s2_source",
    backendRedirect.valid && backendRedirect.bits.isMisPred &&
      redirectPerfMeta.bpSource.s2Override && !redirectPerfMeta.bpSource.s3Override,
    perf_mispredS2SourceVec
  )
  XSPerfSeqAccumulate(
    "resolve_branch_mispredicts_s3_source",
    backendRedirect.valid && backendRedirect.bits.isMisPred && redirectPerfMeta.bpSource.s3Override,
    perf_mispredS3SourceVec
  )
  XSPerfAccumulate("resolve_redirects", backendRedirect.valid)
  XSPerfAccumulate("resolve_branch_mispredicts", backendRedirect.valid && backendRedirect.bits.isMisPred)
  XSPerfAccumulate("resolve_other_redirects", backendRedirect.valid && !backendRedirect.bits.isMisPred)

  // Commit-time statistics, should be correct-path only
  XSPerfSeqAccumulate(
    "commit_branch",
    commit,
    Seq(
      ("num", true.B, PopCount(commitPerfMeta.isCfi)),
      ("mispredicts", true.B, commitPerfMeta.mispredict)
    )
  )

  private def PerfNumCfiWithAttr(
      perfMeta: PerfMeta,
      withAttr: BranchAttribute => Bool
  ): UInt =
    PopCount(perfMeta.isCfi zip perfMeta.cfiAttr map { case (v, attr) => v && withAttr(attr) })

  XSPerfSeqAccumulate(
    "commit_branch_type",
    commit,
    Seq(
      ("conditional", true.B, PerfNumCfiWithAttr(commitPerfMeta, attr => attr.isConditional)),
      ("direct", true.B, PerfNumCfiWithAttr(commitPerfMeta, attr => attr.isDirect)),
      ("indirect", true.B, PerfNumCfiWithAttr(commitPerfMeta, attr => attr.isIndirect)),
      (
        "indirect_retcall",
        true.B,
        PerfNumCfiWithAttr(commitPerfMeta, attr => attr.isReturnAndCall && attr.isIndirect)
      ),
      ("call", true.B, PerfNumCfiWithAttr(commitPerfMeta, attr => attr.isCall)),
      ("ret", true.B, PerfNumCfiWithAttr(commitPerfMeta, attr => attr.isReturn))
    )
  )

  private val perf_commitHasMispredict = commit && commitPerfMeta.mispredict
  private val perf_commitHasMispredictConditional =
    perf_commitHasMispredict && commitPerfMeta.mispredictBranchInfo.attribute.isConditional

  XSPerfSeqAccumulate(
    "commit_branch_mispredicts_s1_mispred_s1_source",
    perf_commitHasMispredict &&
      !commitPerfMeta.bpuPerf.bpSource.s2Override && !commitPerfMeta.bpuPerf.bpSource.s3Override,
    BpuPredictionSource.Stage1.getValidSeq(commitPerfMeta.bpuPerf.bpSource.s1Source)
  )
  XSPerfSeqAccumulate(
    "commit_branch_mispredicts_s2_mispred_s2_source",
    perf_commitHasMispredict &&
      commitPerfMeta.bpuPerf.bpSource.s2Override && !commitPerfMeta.bpuPerf.bpSource.s3Override,
    BpuPredictionSource.Stage2.getValidSeq(commitPerfMeta.bpuPerf.bpSource.s2Source)
  )
  XSPerfSeqAccumulate(
    "commit_branch_mispredicts_s1_source",
    perf_commitHasMispredict,
    BpuPredictionSource.Stage1.getValidSeq(commitPerfMeta.bpuPerf.bpSource.s1Source)
  )
  XSPerfSeqAccumulate(
    "commit_branch_mispredicts_s2_source",
    perf_commitHasMispredict,
    BpuPredictionSource.Stage2.getValidSeq(commitPerfMeta.bpuPerf.bpSource.s2Source)
  )
  XSPerfSeqAccumulate(
    "commit_branch_mispredicts_s3_source",
    perf_commitHasMispredict,
    BpuPredictionSource.Stage3.getValidSeq(commitPerfMeta.bpuPerf.bpSource.s3Source)
  )
  XSPerfSeqAccumulate(
    "commit_branch_mispredicts_reason",
    perf_commitHasMispredict,
    BlameBpuSource.BlameType.getValidSeq(BlameBpuSource(
      perf_commitHasMispredict,
      commitPerfMeta.bpuPerf,
      commitPerfMeta.mispredictBranchInfo
    ))
  )
  XSPerfSeqAccumulate(
    "commit_conditional_branch_mispredicts_reason",
    perf_commitHasMispredictConditional,
    BlameBpuSource.BlameType.getValidSeq(BlameBpuSource(
      perf_commitHasMispredictConditional,
      commitPerfMeta.bpuPerf,
      commitPerfMeta.mispredictBranchInfo
    ))
  )

  private val mispredictAttr = commitPerfMeta.mispredictBranchInfo.attribute
  XSPerfSeqAccumulate(
    "commit_branch_mispredicts_type",
    perf_commitHasMispredict,
    Seq(
      ("conditional", mispredictAttr.isConditional),
      ("direct", mispredictAttr.isDirect),
      ("indirect", mispredictAttr.isIndirect),
      ("indirect_retcall", mispredictAttr.isReturnAndCall && mispredictAttr.isIndirect),
      ("call", mispredictAttr.isCall),
      ("ret", mispredictAttr.isReturn)
    )
  )

  XSPerfSeqRolling(
    "rolling_commit_mispredict",
    perf_commitHasMispredict,
    Seq(
      ("conditional", mispredictAttr.isConditional),
      ("direct", mispredictAttr.isDirect),
      ("indirect", mispredictAttr.isIndirect),
      ("indirect_retcall", mispredictAttr.isReturnAndCall && mispredictAttr.isIndirect),
      ("call", mispredictAttr.isCall),
      ("ret", mispredictAttr.isReturn)
    ),
    10000,
    clock,
    reset
  )

  XSPerfRolling("rolling_ifu_redirect", io.fromIfu.wbRedirect.valid, 10000, clock, reset)

  XSPerfHistogram(
    "distance_between_bpu_commit",
    distanceBetween(bpuPtr(0), commitPtr(0)),
    true.B,
    0,
    FtqSize + 1
  )
  XSPerfHistogram(
    "distance_between_ifu_commit",
    distanceBetween(fetchPtr(0), commitPtr(0)),
    true.B,
    0,
    FtqSize + 1
  )
  XSPerfHistogram(
    "distance_between_bpu_ifu",
    distanceBetween(bpuPtr(0), fetchPtr(0)),
    true.B,
    0,
    FtqSize + 1
  )
  XSPerfAccumulate(
    "total_commits",
    commit
  )
  XSPerfAccumulate(
    "total_fetch",
    io.toICache.toMainPipe.fire
  )
  XSPerfAccumulate(
    "1fetch",
    io.toICache.toMainPipe.fire && !io.fromICache.fromMainPipe.realTwoFetchValid
  )
  XSPerfAccumulate(
    "2fetch",
    io.toICache.toMainPipe.fire && io.fromICache.fromMainPipe.realTwoFetchValid
  )
  XSPerfSeqAccumulate(
    "2fetch_fail_reason",
    io.toICache.toMainPipe.fire && !io.fromICache.fromMainPipe.realTwoFetchValid,
    Seq(
      ("fb_not_passed_pnr", !passedPnr(fetchPtr(1))),
      ("fb1_exception", backendException.hasException && backendFlagPtr === fetchPtr(0)),
      ("fb2_exception", backendException.hasException && backendFlagPtr === fetchPtr(1)),
      ("total_size", (fetchReq(0).size +& fetchReq(1).size) > FetchBlockInstNum.U),
      ("page_conflict", fetchReq(0).vPageNumber =/= fetchReq(1).vPageNumber)
    ) ++ TwoFetchFailReason.getValidSeq(io.fromICache.fromMainPipe.perf_twoFetchFailReason),
    withPriority = true
  )

  XSPerfAccumulate("semantage_ftq_partial_rollback", redDoPartialRollback)
  XSPerfAccumulate(
    "semantage_ftq_preserved_slots",
    Mux(
      backendRedirect.valid && backendRedirect.bits.isMisPred && enableFtqPartialRollback,
      PopCount(redPreservedSlots),
      0.U
    )
  )
  XSPerfAccumulate("semantage_ftq_s3_confirmed", io.fromBpu.meta.valid && !redirect.valid)
}
