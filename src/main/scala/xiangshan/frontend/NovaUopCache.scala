// Copyright (c) 2024-2026 Beijing Institute of Open Source Chip (BOSC)
// Copyright (c) 2020-2026 Institute of Computing Technology, Chinese Academy of Sciences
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

package xiangshan.frontend

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.Constantin
import utility.InstSeqNum
import utility.UIntToMask
import utility.XORFold
import utility.XSPerfAccumulate
import utility.sram.SRAMTemplate
import xiangshan.TriggerAction
import xiangshan.frontend.bpu.HalfAlignHelper
import xiangshan.frontend.ftq.BpuFlushInfo
import xiangshan.frontend.ftq.FtqPtr
import xiangshan.frontend.ftq.FtqToMainPipeBundle
import xiangshan.frontend.ftq.FtqToPrefetchBundle
import xiangshan.frontend.ibuffer.IBufPtr

/**
  * Shared ICache <-> NovaUopCache bypass control & status bundle.
  */
class ICacheUcBypassIO(implicit p: Parameters) extends FrontendBundle {
  // Status from ICache
  val wayLookupEmpty:    Bool = Output(Bool())
  val wayLookupValid:    Bool = Output(Bool())
  val wayLookupTwoValid: Bool = Output(Bool())
  val wayLookupHeadSafe: Bool = Output(Bool())
  val prefetcherIdle:    Bool = Output(Bool())
  val mainPipeIdle:      Bool = Output(Bool())
  val icacheInvalidate:  Bool = Output(Bool())
  // Control from NovaUopCache
  val bypassCase1: Bool = Input(Bool()) // lockstep: consume toPrefetch + toMainPipe
  val bypassCase2: Bool = Input(Bool()) // steady-state: consume toMainPipe + pop 1 WayLookup
  val ucHolding:   Bool = Input(Bool()) // s1_valid held: prevent mainPipe race on hit->miss
}

/**
  * Compact unrotated (shift = 0) pre-decoded fetch block payload stored in 128-set SRAM.
  */
class NovaUcPayload(implicit p: Parameters) extends FrontendBundle {
  val instrs:         Vec[UInt]           = Vec(FetchBlockInstNum, UInt(32.W))
  val isRvc:          Vec[Bool]           = Vec(FetchBlockInstNum, Bool())
  val pcOffset:       Vec[UInt]           = Vec(FetchBlockInstNum, UInt(7.W))
  val instrEndOffset: Vec[InstrEndOffset] = Vec(FetchBlockInstNum, new InstrEndOffset)
}

/**
  * Passive fill bundle from IFU wb stage (1 cycle after s2_fire, PredChecker-verified).
  */
class NovaUcFillBundle(implicit p: Parameters) extends FrontendBundle {
  val startVAddr:     UInt          = UInt(GuardedVAddrBits.W)
  val taken:          Bool          = Bool()
  val takenCfiOffset: UInt          = UInt(CfiPositionWidth.W)
  val instrCount:     UInt          = UInt(log2Ceil(IBufferEnqueueWidth).W)
  val payload:        NovaUcPayload = new NovaUcPayload
}

/**
  * Tag entry stored in pure-FF 128-set x 4-way array for 0-cycle hit & instrCount lookup.
  */
class NovaUcTagEntry(implicit p: Parameters) extends FrontendBundle {
  val startVAddr:     UInt = UInt(GuardedVAddrBits.W)
  val taken:          Bool = Bool()
  val takenCfiOffset: UInt = UInt(CfiPositionWidth.W)
  val instrCount:     UInt = UInt(log2Ceil(IBufferEnqueueWidth).W)
}

/**
  * XS-NovaFront Milestone 3A: Clean-Sheet 512-entry NovaUopCache
  *
  * - 128 sets x 4 ways (512 entries), 3-bit tree-PLRU per set.
  * - Pure-FF Tag Array (0-cycle combinational hit & exact instrCount for IBuffer.allowEnq).
  * - 4 x 128-set 1R1W SRAMTemplate Data Payload Array (4x shallower than 512-set N7 3.0 GHz limit).
  * - Dual-mode bypass:
  *   * Case 1 (WayLookup empty + ICache/IFU idle): lockstep consumes toPrefetch + toMainPipe,
  *     slashing post-redirect latency from 7 cycles to 1 cycle.
  *   * Case 2 (WayLookup non-empty + MainPipe/IFU idle + single-fetch): consumes toMainPipe
  *     and pops 1 WayLookup entry without downgrading eligible 2-fetch, enabling continuous
  *     1-cycle streaming straight into IBuffer.
  * - 100% PredChecker-verified passive fill from IFU wb stage + 1-cycle coherent invalidation.
  */
class NovaUopCache(implicit p: Parameters) extends FrontendModule with HalfAlignHelper {
  private val UcSets    = 128
  private val UcWays    = 4
  private val UcSetBits = log2Ceil(UcSets)
  private val UcWayBits = log2Ceil(UcWays)

  class NovaUopCacheIO(implicit p: Parameters) extends FrontendBundle {
    // Coherent invalidation & flushes
    val invalidate:      Bool         = Input(Bool())
    val redirectFlush:   Bool         = Input(Bool())
    val ifuWbRedirect:   Bool         = Input(Bool())
    val flushFromBpu:    BpuFlushInfo = Input(new BpuFlushInfo)
    val triggerEnabled:  Bool         = Input(Bool())

    // FTQ snooped requests
    val toPrefetchValid: Bool                = Input(Bool())
    val toPrefetchBits:  FtqToPrefetchBundle = Input(new FtqToPrefetchBundle)
    val toMainPipeValid: Bool                = Input(Bool())
    val toMainPipeBits:  FtqToMainPipeBundle = Input(new FtqToMainPipeBundle)

    // ICache status & bypass control
    val icache: ICacheUcBypassIO = Flipped(new ICacheUcBypassIO)

    // IFU coordination & passive fill
    val ifuIdle:            Bool                    = Input(Bool())
    val ifuPrevEndIsHalfRvi: Bool                   = Input(Bool())
    val ifuCurEnqPtr:       IBufPtr                 = Input(new IBufPtr)
    val ifuUcEnq:           Valid[UInt]             = Output(Valid(UInt(log2Ceil(IBufferEnqueueWidth).W)))
    val fill:               Valid[NovaUcFillBundle] = Flipped(Valid(new NovaUcFillBundle))

    // IBuffer direct enqueue + lookahead prevInstrCount
    val toIBuffer:           DecoupledIO[FetchToIBuffer] = DecoupledIO(new FetchToIBuffer)
    val prevInstrCountValid: Bool                        = Output(Bool())
    val prevInstrCount:      UInt                        = Output(UInt(log2Ceil(IBufferEnqueueWidth).W))
  }

  val io: NovaUopCacheIO = IO(new NovaUopCacheIO)

  private val enableNovaUc = Constantin.createRecord("EnableNovaUc", true)

  private def getUcSetIdx(vaddr: UInt): UInt = vaddr(UcSetBits + 3, 4)

  private def getPlruVictim(state: UInt): UInt =
    Mux(
      !state(2),
      Mux(!state(1), 0.U(UcWayBits.W), 1.U(UcWayBits.W)),
      Mux(!state(0), 2.U(UcWayBits.W), 3.U(UcWayBits.W))
    )

  private def updatePlru(state: UInt, way: UInt): UInt = {
    val nextRoot  = !way(1)
    val nextLeft  = Mux(!way(1), !way(0), state(1))
    val nextRight = Mux(way(1), !way(0), state(0))
    Cat(nextRoot, nextLeft, nextRight)
  }

  // ---------------------------------------------------------------------------
  // 1. Storage: Pure-FF Tag Array + 4 x 128-set 1R1W SRAMTemplate Data Array
  // ---------------------------------------------------------------------------
  private val validArray = RegInit(VecInit(Seq.fill(UcSets)(VecInit(Seq.fill(UcWays)(false.B)))))
  private val tagArray   = Reg(Vec(UcSets, Vec(UcWays, new NovaUcTagEntry)))
  private val plruArray  = RegInit(VecInit(Seq.fill(UcSets)(0.U(3.W))))

  private val dataSrams = Seq.tabulate(UcWays) { w =>
    Module(new SRAMTemplate(
      new NovaUcPayload,
      set = UcSets,
      way = 1,
      shouldReset = false,
      singlePort = false
    )).suggestName(s"nova_uc_data_w$w")
  }

  // ---------------------------------------------------------------------------
  // 2. Stage 1 Output State (1-cycle SRAM read + 1-entry skid buffer on stall)
  // ---------------------------------------------------------------------------
  private val s1_valid       = RegInit(false.B)
  private val s1_fromSram    = RegInit(false.B)
  private val s1_way         = Reg(UInt(UcWayBits.W))
  private val s1_ftqIdx      = Reg(new FtqPtr)
  private val s1_startVAddr  = Reg(GuardedPc())
  private val s1_instrCount  = Reg(UInt(log2Ceil(IBufferEnqueueWidth).W))
  private val s1_enqPtr      = Reg(new IBufPtr)
  private val s1_holdPayload = Reg(new NovaUcPayload)

  private val s1_flush = io.redirectFlush ||
    io.ifuWbRedirect ||
    io.flushFromBpu.shouldFlushByStage3(s1_ftqIdx, s1_valid)
  private val s1_fire      = s1_valid && !s1_flush && io.toIBuffer.ready
  private val s1_canAccept = !s1_valid || s1_fire || s1_flush

  // ---------------------------------------------------------------------------
  // 3. Stage 0 Combinational Tag Lookup & Dual-Mode Bypass Qualification
  // ---------------------------------------------------------------------------
  private val req0              = io.toMainPipeBits.req(0)
  private val req1Valid         = if (FetchPorts > 1) io.toMainPipeBits.req(1).valid else false.B
  private val prefReq0          = io.toPrefetchBits.req(0)
  private val prefSingleFdip    = prefReq0.source.isFdip &&
    (!io.toPrefetchBits.twoPrefetchCase.valid || !io.toPrefetchBits.req(1).source.isFdip)
  private val req0BpuFlush      = io.flushFromBpu.shouldFlushByStage2(req0.ftqIdx, true.B) ||
    io.flushFromBpu.shouldFlushByStage3(req0.ftqIdx, true.B)

  private val reqStartUInt         = req0.startVAddr.toUInt
  private val lookupSetIdx         = getUcSetIdx(reqStartUInt)
  private val lookupTakenCfiOffset = getFtqOffset(req0.startVAddr, req0.endPosition)

  private val doFill        = io.fill.valid && !io.invalidate
  private val fillSetIdx    = getUcSetIdx(io.fill.bits.startVAddr)
  private val fillConflict  = doFill && (fillSetIdx === lookupSetIdx)

  private val setValids = validArray(lookupSetIdx)
  private val setTags   = tagArray(lookupSetIdx)

  private val wayHits = VecInit((0 until UcWays).map { w =>
    setValids(w) &&
    (setTags(w).startVAddr === reqStartUInt) &&
    (setTags(w).taken === req0.taken) &&
    (setTags(w).takenCfiOffset === lookupTakenCfiOffset)
  })
  private val tagHit        = wayHits.asUInt.orR && !io.invalidate && !fillConflict
  private val hitWay        = OHToUInt(wayHits)
  private val hitInstrCount = Mux1H(wayHits, setTags.map(_.instrCount))

  private val commonQual = enableNovaUc &&
    !io.invalidate &&
    !io.redirectFlush &&
    !io.ifuWbRedirect &&
    !io.triggerEnabled &&
    !io.ifuPrevEndIsHalfRvi &&
    io.ifuIdle &&
    io.icache.mainPipeIdle &&
    io.toMainPipeValid &&
    req0.valid &&
    !req0.hasBackendException &&
    !req0.hasSatpFlush &&
    !req0BpuFlush &&
    s1_canAccept

  // Case 1: WayLookup empty & PrefetchPipe idle (post-redirect lockstep, saves 6 cycles)
  private val canCase1 = commonQual &&
    io.icache.wayLookupEmpty &&
    io.icache.prefetcherIdle &&
    io.toPrefetchValid &&
    prefSingleFdip &&
    (prefReq0.ftqIdx === req0.ftqIdx) &&
    !prefReq0.backendException.hasException

  // Case 2: WayLookup non-empty; stay in 1-cycle streaming whenever hitInstrCount >= DecodeWidth,
  // yielding to ICache+IFU 2-fetch only for tiny blocks (< DecodeWidth) when 2 blocks are ready.
  private val twoFetchEligible     = req1Valid && io.icache.wayLookupTwoValid
  private val twoFetchPreferICache = twoFetchEligible && (hitInstrCount < DecodeWidth.U)
  private val canCase2 = commonQual &&
    !io.icache.wayLookupEmpty &&
    io.icache.wayLookupValid &&
    io.icache.wayLookupHeadSafe

  private val bypassCase1 = canCase1 && tagHit
  private val bypassCase2 = !canCase1 && canCase2 && tagHit && !twoFetchPreferICache
  private val bypassFire  = bypassCase1 || bypassCase2

  io.icache.bypassCase1 := bypassCase1
  io.icache.bypassCase2 := bypassCase2
  io.icache.ucHolding   := s1_valid

  // Fire 1R read only on the single winning way's SRAM
  for (w <- 0 until UcWays) {
    dataSrams(w).io.r.req.valid       := bypassFire && wayHits(w)
    dataSrams(w).io.r.req.bits.setIdx := lookupSetIdx
  }

  // Track exact IBuffer enqueue pointer across back-to-back streaming
  private val nextEnqPtr = Mux(s1_valid && !s1_flush, s1_enqPtr + s1_instrCount, io.ifuCurEnqPtr)

  when(bypassFire) {
    s1_valid      := true.B
    s1_fromSram   := true.B
    s1_way        := hitWay
    s1_ftqIdx     := req0.ftqIdx
    s1_startVAddr := req0.startVAddr
    s1_instrCount := hitInstrCount
    s1_enqPtr     := nextEnqPtr
  }.elsewhen(s1_fire || s1_flush) {
    s1_valid    := false.B
    s1_fromSram := false.B
  }.elsewhen(s1_valid && s1_fromSram) {
    // Capture SRAM read output into skid register while IBuffer stalls
    val sramOutVec = VecInit(dataSrams.map(_.io.r.resp.data(0)))
    s1_holdPayload := sramOutVec(s1_way)
    s1_fromSram    := false.B
  }

  // ---------------------------------------------------------------------------
  // 4. Stage 1 Output Assembly (4-bank alignment + FetchToIBuffer reconstruction)
  // ---------------------------------------------------------------------------
  private val sramReadVec = VecInit(dataSrams.map(_.io.r.resp.data(0)))
  private val s1_payload  = Mux(s1_fromSram, sramReadVec(s1_way), s1_holdPayload)

  private val shift      = s1_enqPtr.value(1, 0)
  private val rawValid   = UIntToMask(s1_instrCount, FetchBlockInstNum)
  private val alignedVal = (rawValid << shift)(IBufferEnqueueWidth - 1, 0)
  private val lastRawIdx = Mux(s1_instrCount > 0.U, s1_instrCount - 1.U, 0.U)
  private val lastMask   = Mux(s1_instrCount > 0.U, UIntToOH(lastRawIdx +& shift, IBufferEnqueueWidth), 0.U(IBufferEnqueueWidth.W))

  private val rawPcs = VecInit((0 until FetchBlockInstNum).map(i => (s1_startVAddr + s1_payload.pcOffset(i)).unGuard))
  private val rawFoldPcs = VecInit(rawPcs.map(pc => XORFold(pc(VAddrBits - 1, 1), MemPredPCWidth)))

  private def alignLeft[T <: Data](in: Vec[T], sh: UInt, zero: T): Vec[T] = {
    VecInit((0 until IBufferEnqueueWidth).map { outIdx =>
      MuxLookup(sh, zero)(
        (0 until 4).map { s =>
          val srcIdx = outIdx - s
          val elem =
            if (srcIdx >= 0 && srcIdx < FetchBlockInstNum) in(srcIdx)
            else zero
          s.U(2.W) -> elem
        }
      )
    })
  }

  private val out = Wire(new FetchToIBuffer)
  out.instrs           := alignLeft(s1_payload.instrs, shift, 0.U(32.W))
  out.valid            := alignedVal
  out.enqEnable        := alignedVal
  out.isRvc            := alignLeft(s1_payload.isRvc, shift, false.B)
  out.foldpc           := alignLeft(rawFoldPcs, shift, 0.U(MemPredPCWidth.W))
  out.instrEndOffset   := alignLeft(s1_payload.instrEndOffset, shift, 0.U.asTypeOf(new InstrEndOffset))
  out.exceptionType    := ExceptionType.None
  out.isBackendException := false.B
  out.hasSatpFlush     := false.B
  out.exceptionCrossPage := false.B
  out.exceptionMask    := 0.U
  out.triggered        := VecInit(Seq.fill(IBufferEnqueueWidth)(TriggerAction.None))
  out.isLastInFtqEntry := VecInit(lastMask.asBools)
  out.pc               := alignLeft(rawPcs, shift, 0.U.asTypeOf(Pc()))
  out.prevIBufEnqPtr   := s1_enqPtr
  out.prevInstrCount   := Mux(bypassFire, hitInstrCount, s1_instrCount)
  out.debug_seqNum     := VecInit(Seq.fill(IBufferEnqueueWidth)(0.U.asTypeOf(new InstSeqNum)))
  out.ftqPtr           := VecInit(Seq.fill(IBufferEnqueueWidth)(s1_ftqIdx))
  out.topdownInfo      := 0.U.asTypeOf(out.topdownInfo)

  io.toIBuffer.valid := s1_valid && !s1_flush
  io.toIBuffer.bits  := out

  // Lookahead prevInstrCount for IBuffer.allowEnq on cycle T (before s1_valid asserts on T+1)
  io.prevInstrCountValid := bypassFire || (s1_valid && !s1_fire && !s1_flush)
  io.prevInstrCount      := Mux(bypassFire, hitInstrCount, s1_instrCount)

  // Keep IFU's s1_prevIBufEnqPtrDup synchronized with IBuffer.enqPtr
  io.ifuUcEnq.valid := s1_fire
  io.ifuUcEnq.bits  := s1_instrCount

  // ---------------------------------------------------------------------------
  // 5. Passive Fill (PredChecker-verified from IFU wb stage) & 1-Cycle Invalidate
  // ---------------------------------------------------------------------------
  private val fillSetVal = validArray(fillSetIdx)
  private val fillSetTag = tagArray(fillSetIdx)
  private val fillMatchWays = VecInit((0 until UcWays).map { w =>
    fillSetVal(w) &&
    (fillSetTag(w).startVAddr === io.fill.bits.startVAddr) &&
    (fillSetTag(w).taken === io.fill.bits.taken) &&
    (fillSetTag(w).takenCfiOffset === io.fill.bits.takenCfiOffset)
  })
  private val fillHasMatch    = fillMatchWays.asUInt.orR
  private val fillInvalidMask = VecInit(fillSetVal.map(!_)).asUInt
  private val fillHasInvalid  = fillInvalidMask.orR
  private val fillAllocWay = Mux(
    fillHasMatch,
    OHToUInt(fillMatchWays),
    Mux(fillHasInvalid, PriorityEncoder(fillInvalidMask), getPlruVictim(plruArray(fillSetIdx)))
  )

  for (w <- 0 until UcWays) {
    dataSrams(w).io.w.req.valid       := doFill && (fillAllocWay === w.U)
    dataSrams(w).io.w.req.bits.setIdx := fillSetIdx
    dataSrams(w).io.w.req.bits.data(0) := io.fill.bits.payload
  }

  when(io.invalidate) {
    for (s <- 0 until UcSets) {
      for (w <- 0 until UcWays) {
        validArray(s)(w) := false.B
      }
      plruArray(s) := 0.U
    }
  }.otherwise {
    when(bypassFire) {
      plruArray(lookupSetIdx) := updatePlru(plruArray(lookupSetIdx), hitWay)
    }
    when(doFill) {
      val newTag = Wire(new NovaUcTagEntry)
      newTag.startVAddr     := io.fill.bits.startVAddr
      newTag.taken          := io.fill.bits.taken
      newTag.takenCfiOffset := io.fill.bits.takenCfiOffset
      newTag.instrCount     := io.fill.bits.instrCount

      validArray(fillSetIdx)(fillAllocWay) := true.B
      tagArray(fillSetIdx)(fillAllocWay)   := newTag
      plruArray(fillSetIdx)                := updatePlru(plruArray(fillSetIdx), fillAllocWay)
    }
  }

  // ---------------------------------------------------------------------------
  // 6. Performance Counters
  // ---------------------------------------------------------------------------
  XSPerfAccumulate("nova_uc_lookup_case1", canCase1)
  XSPerfAccumulate("nova_uc_lookup_case2", !canCase1 && canCase2)
  XSPerfAccumulate("nova_uc_hit_case1", bypassCase1)
  XSPerfAccumulate("nova_uc_hit_case2", bypassCase2)
  XSPerfAccumulate("nova_uc_case2_yield_2fetch", !canCase1 && canCase2 && tagHit && twoFetchPreferICache)
  XSPerfAccumulate("nova_uc_enq_fire", s1_fire)
  XSPerfAccumulate("nova_uc_fill", doFill)
  XSPerfAccumulate("nova_uc_invalidate", io.invalidate)
}
