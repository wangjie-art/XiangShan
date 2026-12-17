// Copyright (c) 2025-2026 Wangjie & XiangShan Integration
// Licensed under Mulan PSL v2.

package xiangshan.frontend.bpu.semantage

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.XSPerfAccumulate
import utility.sram.SRAMTemplate
import xiangshan.frontend.GuardedPcInit
import xiangshan.frontend.PcInit
import xiangshan.frontend.bpu.BpuModule
import xiangshan.frontend.icache.PrefetchSource

class ShadowShapeEntry(tagBits: Int) extends Bundle {
  val valid:     Bool = Bool()
  val tag:       UInt = UInt(tagBits.W)
  val condCount: UInt = UInt(2.W)
  val exitType:  UInt = UInt(2.W)
  val lastMask:  UInt = UInt(4.W)
  val useful:    UInt = UInt(2.W)
}

class ShadowDirectEntry(tagBits: Int, targetBits: Int, forkPtrBits: Int) extends Bundle {
  val valid:    Bool = Bool()
  val tag:      UInt = UInt(tagBits.W)
  val targetPc: UInt = UInt(targetBits.W)
  val conf:     UInt = UInt(2.W)
  val isFork:   Bool = Bool()
  val forkPtr:  UInt = UInt(forkPtrBits.W)
}

class ShadowForkEntry(tagBits: Int, targetBits: Int) extends Bundle {
  val valid:       Bool = Bool()
  val tag:         UInt = UInt(tagBits.W)
  val altTargetPc: UInt = UInt(targetBits.W)
  val altConf:     UInt = UInt(2.W)
}

/**
 * Wangjie Rev 4.0 Mode C Macro-Twig Shadow Prefetcher (rvi_shadow_pf.sv & semantage_shadow_prefetcher.sv):
 * - 512 x 4-Way (2,048-entry, 10.22 KiB class) DirectSynapse Topology Walker + LeanFork Secondary Synapse
 * - Non-Interrupting Autonomous 1-Hop/Cycle Walker (Hop 1..6):
 *   * Re-anchors immediately ONLY on frontend/backend redirect or BPU S2/S3 override
 *   * Steady-state S1 stream anchors walker ONLY when idle or on topology miss (eliminates 0-hop dormancy!)
 * - 256-Access Sliding-Window TC-Hit-Rate Adaptive L1 ITLB Gate (< 218 / 256 ~= 85.15%):
 *   * Cloud large-footprint regime (TC hit < 85.15%): Hop 1..2 emit ShadowTier1 (L1I + L2 + L1 ITLB allowed)
 *   * High-TC-hit / SPEC06 regime (TC hit >= 85.15%): Hop 1..2 emit ShadowTier2 (L1I + L2, zero L1 ITLB pollution)
 *   * Hop 3: ShadowTier2 (L1I + L2, zero L1 ITLB pollution)
 *   * Hop 4..6 & LeanFork: ShadowTier3 (L2 Only, zero L1I & zero L1 ITLB pollution)
 */
class SemantageShadowPrefetcher(implicit p: Parameters)
    extends BpuModule
    with HasSemantageParameters {

  class SemantageShadowPrefetcherIO extends Bundle {
    val enable:         Bool                                    = Input(Bool())
    val flushRedirect:  Bool                                    = Input(Bool())
    val anchor:         SemantageShadowAnchor                   = Input(new SemantageShadowAnchor)
    val train:          SemantageShadowTrain                    = Input(new SemantageShadowTrain)
    val tcFeedback:     IfuToFtqTcFeedbackIO                    = Input(new IfuToFtqTcFeedbackIO)
    val prefetchReq:    DecoupledIO[SemantageShadowPrefetchReq] = DecoupledIO(new SemantageShadowPrefetchReq)
    val itlbGateEnable: Bool                                    = Output(Bool())
    val sramResetDone:  Bool                                    = Output(Bool())
  }

  val io: SemantageShadowPrefetcherIO = IO(new SemantageShadowPrefetcherIO)

  private val forkPtrBits = log2Ceil(ShadowForkSets)
  private val winWidth    = log2Ceil(ShadowTcWinSize) + 1

  private val shapeTbl = Module(new SRAMTemplate(
    new ShadowShapeEntry(ShadowShapeTagBits),
    set = ShadowShapeSets,
    way = ShadowShapeWays,
    singlePort = false,
    shouldReset = true,
    holdRead = true,
    bypassWrite = true,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_shadow_shape")
  ))

  private val directTbl = Module(new SRAMTemplate(
    new ShadowDirectEntry(ShadowDirectTagBits, VAddrBits, forkPtrBits),
    set = ShadowDirectSets,
    way = ShadowDirectWays,
    singlePort = false,
    shouldReset = true,
    holdRead = true,
    bypassWrite = true,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_shadow_direct")
  ))

  private val forkTbl = Module(new SRAMTemplate(
    new ShadowForkEntry(ShadowForkTagBits, VAddrBits),
    set = ShadowForkSets,
    way = ShadowForkWays,
    singlePort = false,
    shouldReset = true,
    holdRead = true,
    bypassWrite = true,
    hasMbist = hasMbist,
    hasSramCtl = hasSramCtl,
    suffix = Option("semantage_shadow_fork")
  ))

  io.sramResetDone := shapeTbl.io.resetDone && directTbl.io.resetDone && forkTbl.io.resetDone

  /* *** Pure Word-Aligned Topology Hashing (matching rvi_shadow_pf.sv) *** */
  private val dIdxBits = log2Ceil(ShadowDirectSets)
  private def shapeSet(pc: UInt): UInt = pc(log2Ceil(ShadowShapeSets) + 5, 6)
  private def shapeTag(pc: UInt): UInt = pc(ShadowShapeTagBits + 5, 6) ^ pc(ShadowShapeTagBits + 13, 14)

  private def directSet(pc: UInt): UInt = {
    val pcW = pc(VAddrBits - 1, 2)
    pcW(dIdxBits - 1, 0) ^ pcW(2 * dIdxBits - 1, dIdxBits)
  }
  private def directTag(pc: UInt): UInt = {
    val pcW = pc(VAddrBits - 1, 2)
    pcW(dIdxBits + ShadowDirectTagBits - 1, dIdxBits) ^
      pcW((dIdxBits + 2 * ShadowDirectTagBits - 1).min(VAddrBits - 3), dIdxBits + ShadowDirectTagBits).pad(ShadowDirectTagBits)
  }

  private def forkSet(pc: UInt, dirMask: UInt): UInt =
    (pc(log2Ceil(ShadowForkSets) + 5, 6) ^ dirMask.pad(log2Ceil(ShadowForkSets)))(log2Ceil(ShadowForkSets) - 1, 0)
  private def forkTag(pc: UInt): UInt = pc(ShadowForkTagBits + 6, 7)

  /* --------------------------------------------------------------------------------------------------------------
     1. 256-Access Sliding-Window TC-Hit-Rate Adaptive L1 ITLB Gate (rvi_shadow_pf.sv lines 187-198)
     -------------------------------------------------------------------------------------------------------------- */
  private val winTotal      = RegInit(0.U(winWidth.W))
  private val winHit        = RegInit(0.U(winWidth.W))
  private val itlbPfGateEnQ = RegInit(false.B) // Safe reset default: protect 64e FA L1 ITLB until low TC hit rate seen

  when(io.enable && io.tcFeedback.respValid) {
    val nextHit = winHit + Mux(io.tcFeedback.hit, 1.U, 0.U)
    when(winTotal === (ShadowTcWinSize - 1).U) {
      itlbPfGateEnQ := nextHit < ShadowTcItlbGateThresh.U
      winTotal      := 0.U
      winHit        := 0.U
    }.otherwise {
      winTotal := winTotal + 1.U
      winHit   := nextHit
    }
  }
  io.itlbGateEnable := itlbPfGateEnQ

  /* --------------------------------------------------------------------------------------------------------------
     2. Recent-8 Cacheline Prefetch Deduplication Filter
     -------------------------------------------------------------------------------------------------------------- */
  private val recentLines = RegInit(VecInit.fill(ShadowRecentFilter)(0.U((VAddrBits - 6).W)))
  private val recentValid = RegInit(VecInit.fill(ShadowRecentFilter)(false.B))
  private val recentPtr   = RegInit(0.U(log2Ceil(ShadowRecentFilter).W))

  private def isRecentLine(pc: UInt): Bool = {
    val lineAddr = pc(VAddrBits - 1, 6)
    VecInit((0 until ShadowRecentFilter).map(i => recentValid(i) && recentLines(i) === lineAddr)).asUInt.orR
  }

  /* --------------------------------------------------------------------------------------------------------------
     3. Online DirectSynapse & LeanFork Graph Learning
     -------------------------------------------------------------------------------------------------------------- */
  private val recentSynTarget = RegInit(VecInit.fill(64)(0.U(VAddrBits.W)))
  private val recentSynTag    = RegInit(VecInit.fill(64)(0.U(ShadowDirectTagBits.W)))
  private val recentSynValid  = RegInit(VecInit.fill(64)(false.B))
  private val directAllocWay  = RegInit(0.U(log2Ceil(ShadowDirectWays).W))
  private val shapeAllocWay   = RegInit(0.U(log2Ceil(ShadowShapeWays).W))

  shapeTbl.io.w.req.valid  := false.B
  shapeTbl.io.w.req.bits   := DontCare
  directTbl.io.w.req.valid := false.B
  directTbl.io.w.req.bits  := DontCare
  forkTbl.io.w.req.valid   := false.B
  forkTbl.io.w.req.bits    := DontCare

  when(io.train.valid && io.enable && io.sramResetDone) {
    val srcPc = io.train.startPc.toUInt
    val dstPc = io.train.nextPc.toUInt

    val sEntry = Wire(new ShadowShapeEntry(ShadowShapeTagBits))
    sEntry.valid     := true.B
    sEntry.tag       := shapeTag(srcPc)
    sEntry.condCount := io.train.condCount
    sEntry.exitType  := io.train.exitType
    sEntry.lastMask  := io.train.dirMask
    sEntry.useful    := 2.U
    shapeTbl.io.w.apply(
      valid = true.B,
      data = sEntry,
      setIdx = shapeSet(srcPc),
      waymask = UIntToOH(shapeAllocWay, ShadowShapeWays)
    )
    shapeAllocWay := shapeAllocWay + 1.U

    // Link srcPc -> dstPc whenever target enters a distinct 64B cacheline
    when(srcPc(VAddrBits - 1, 6) =/= dstPc(VAddrBits - 1, 6)) {
      val dSet      = directSet(srcPc)
      val dTag      = directTag(srcPc)
      val synIdx      = dSet(5, 0)
      val fSet        = forkSet(srcPc, io.train.dirMask)
      val seenSameSrc = recentSynValid(synIdx) && (recentSynTag(synIdx) === dTag)
      val seenOther   = seenSameSrc && (recentSynTarget(synIdx)(VAddrBits - 1, 6) =/= dstPc(VAddrBits - 1, 6))

      val dEntry = Wire(new ShadowDirectEntry(ShadowDirectTagBits, VAddrBits, forkPtrBits))
      dEntry.valid    := true.B
      dEntry.tag      := dTag
      dEntry.targetPc := Mux(seenOther, recentSynTarget(synIdx), dstPc)
      dEntry.conf     := Mux(seenOther, 2.U, 3.U)
      dEntry.isFork   := seenOther
      dEntry.forkPtr  := fSet

      directTbl.io.w.apply(
        valid = true.B,
        data = dEntry,
        setIdx = dSet,
        waymask = UIntToOH(directAllocWay, ShadowDirectWays)
      )
      directAllocWay := directAllocWay + 1.U

      when(seenOther) {
        val fEntry = Wire(new ShadowForkEntry(ShadowForkTagBits, VAddrBits))
        fEntry.valid       := true.B
        fEntry.tag         := forkTag(srcPc)
        fEntry.altTargetPc := dstPc
        fEntry.altConf     := 2.U
        forkTbl.io.w.apply(
          valid = true.B,
          data = fEntry,
          setIdx = fSet,
          waymask = 1.U(ShadowForkWays.W)
        )
      }.otherwise {
        recentSynValid(synIdx)  := true.B
        recentSynTag(synIdx)    := dTag
        recentSynTarget(synIdx) := dstPc
      }
    }
  }

  /* --------------------------------------------------------------------------------------------------------------
     4. Non-Interrupting Autonomous 1-Hop/Cycle Walker (Hop 1..6) + 4-Entry Decoupled Output Queue
     -------------------------------------------------------------------------------------------------------------- */
  private val walkActive    = RegInit(false.B)
  private val walkQuerySent = RegInit(false.B)
  private val walkPc        = RegInit(0.U(VAddrBits.W))
  private val walkDirMask   = RegInit(0.U(4.W))
  private val walkHop       = RegInit(0.U(4.W))

  private val outQueue = Module(new Queue(new SemantageShadowPrefetchReq, entries = 4, hasFlush = true))
  outQueue.io.flush.get := io.flushRedirect

  // CRITICAL FIX (rvi_shadow_pf.sv lines 206-253):
  // Only force immediate re-anchor on flushRedirect or BPU S2/S3 override (`anchor.isOverride`)!
  // Normal steady-state S1 predictions ONLY seed the walker when `!walkActive` or on a topology miss!
  private val forceReAnchor = io.enable && io.sramResetDone && (io.flushRedirect || (io.anchor.valid && io.anchor.isOverride))
  private val idleSeed      = io.enable && io.sramResetDone && !walkActive && !walkQuerySent && io.anchor.valid && !io.flushRedirect
  private val anchorPc      = Mux(io.anchor.taken, io.anchor.target.unGuard.toUInt, io.anchor.startPc.unGuard.toUInt)

  private val doWalkRead = io.enable && io.sramResetDone && !forceReAnchor && walkActive && !walkQuerySent &&
    (walkHop < ShadowMaxHops.U) && (outQueue.io.count <= 2.U)

  shapeTbl.io.r.apply(doWalkRead, shapeSet(walkPc))
  directTbl.io.r.apply(doWalkRead, directSet(walkPc))
  forkTbl.io.r.apply(doWalkRead, forkSet(walkPc, walkDirMask))

  walkQuerySent := doWalkRead

  private val respPc       = RegEnable(walkPc, doWalkRead)
  private val respHop      = RegEnable(walkHop + 1.U, doWalkRead)
  private val dTagExpected = RegEnable(directTag(walkPc), doWalkRead)

  private val shapeHits = VecInit(shapeTbl.io.r.resp.data.map(e => e.valid && e.tag === shapeTag(respPc)))
  private val shapeHit  = shapeHits.asUInt.orR
  private val shapeNode = Mux1H(PriorityEncoderOH(shapeHits), shapeTbl.io.r.resp.data)

  private val directHits = VecInit(directTbl.io.r.resp.data.map(e => e.valid && e.tag === dTagExpected))
  private val directHit  = directHits.asUInt.orR
  private val directEdge = Mux1H(PriorityEncoderOH(directHits), directTbl.io.r.resp.data)

  private val forkHits = VecInit(forkTbl.io.r.resp.data.map(e => e.valid && e.tag === forkTag(respPc)))
  private val forkHit  = directEdge.isFork && forkHits.asUInt.orR
  private val forkEdge = Mux1H(PriorityEncoderOH(forkHits), forkTbl.io.r.resp.data)

  private val pendingForkValid = RegInit(false.B)
  private val pendingForkAddr  = RegInit(0.U(VAddrBits.W))
  private val pendingForkHop   = RegInit(0.U(4.W))

  outQueue.io.enq.valid := false.B
  outQueue.io.enq.bits  := DontCare

  when(forceReAnchor) {
    pendingForkValid := false.B
    when(io.anchor.valid && !io.flushRedirect) {
      walkActive  := true.B
      walkPc      := anchorPc
      walkDirMask := io.anchor.dirMask
      walkHop     := 0.U
    }.otherwise {
      walkActive := false.B
      walkHop    := 0.U
    }
  }.elsewhen(walkQuerySent && directHit && directEdge.conf >= 1.U) {
    val nextTarget = directEdge.targetPc
    val nextHop    = respHop

    // Rev 4.0 Mode C Tiered Emission + 256-Window TC-Hit-Rate Adaptive L1 ITLB Gate:
    // - Hop 1..2 Direct (!isFork): ShadowTier1 (ITLB allowed) ONLY when itlbPfGateEnQ (TC hit < 85.15%), else ShadowTier2!
    // - Hop 3 Direct (!isFork):    ShadowTier2 (L1I + L2, zero L1 ITLB pollution)
    // - Hop 4..6 or LeanFork:      ShadowTier3 (L2 Only, zero L1I & zero L1 ITLB pollution)
    val emitL1I    = !directEdge.isFork && (nextHop <= 3.U)
    val emitL1Itlb = !directEdge.isFork && (nextHop <= 2.U) && itlbPfGateEnQ
    val tierSource = MuxCase(
      PrefetchSource.ShadowTier3,
      Seq(
        emitL1Itlb -> PrefetchSource.ShadowTier1,
        emitL1I    -> PrefetchSource.ShadowTier2
      )
    )

    val dupFiltered = isRecentLine(nextTarget)
    when(!dupFiltered && outQueue.io.enq.ready) {
      outQueue.io.enq.valid       := true.B
      outQueue.io.enq.bits.vAddr  := GuardedPcInit(PcInit(nextTarget).signGuard.toUInt)
      outQueue.io.enq.bits.source := tierSource
      outQueue.io.enq.bits.hop    := nextHop

      recentLines(recentPtr) := nextTarget(VAddrBits - 1, 6)
      recentValid(recentPtr) := true.B
      recentPtr              := recentPtr + 1.U
    }

    when(forkHit && forkEdge.altConf >= 1.U && !isRecentLine(forkEdge.altTargetPc)) {
      pendingForkValid := true.B
      pendingForkAddr  := forkEdge.altTargetPc
      pendingForkHop   := nextHop
    }

    when(nextHop < ShadowMaxHops.U) {
      walkPc      := nextTarget
      walkDirMask := Mux(shapeHit, shapeNode.lastMask, 0.U)
      walkHop     := nextHop
    }.otherwise {
      walkActive := false.B
    }
  }.elsewhen(pendingForkValid && outQueue.io.enq.ready) {
    outQueue.io.enq.valid       := true.B
    outQueue.io.enq.bits.vAddr  := GuardedPcInit(PcInit(pendingForkAddr).signGuard.toUInt)
    outQueue.io.enq.bits.source := PrefetchSource.ShadowTier3
    outQueue.io.enq.bits.hop    := pendingForkHop
    pendingForkValid            := false.B

    recentLines(recentPtr) := pendingForkAddr(VAddrBits - 1, 6)
    recentValid(recentPtr) := true.B
    recentPtr              := recentPtr + 1.U
  }.elsewhen(walkQuerySent && !directHit) {
    // Topology miss: immediately re-seed from live S1 stream if available
    when(io.anchor.valid && !io.flushRedirect) {
      walkActive  := true.B
      walkPc      := anchorPc
      walkDirMask := io.anchor.dirMask
      walkHop     := 0.U
    }.otherwise {
      walkActive := false.B
    }
  }.elsewhen(idleSeed) {
    walkActive  := true.B
    walkPc      := anchorPc
    walkDirMask := io.anchor.dirMask
    walkHop     := 0.U
  }

  io.prefetchReq <> outQueue.io.deq

  /* *** Performance Telemetry *** */
  XSPerfAccumulate("semantage_shadow_train_nodes", io.train.valid && io.enable)
  XSPerfAccumulate("semantage_shadow_walk_queries", doWalkRead)
  XSPerfAccumulate("semantage_shadow_itlb_gate_open_cycles", io.enable && itlbPfGateEnQ)
  XSPerfAccumulate(
    "semantage_shadow_emit_tier1_l1_itlb",
    io.prefetchReq.fire && io.prefetchReq.bits.source.isShadowTier1
  )
  XSPerfAccumulate(
    "semantage_shadow_emit_tier2_l1_no_itlb",
    io.prefetchReq.fire && io.prefetchReq.bits.source.isShadowTier2
  )
  XSPerfAccumulate(
    "semantage_shadow_emit_tier3_l2_only",
    io.prefetchReq.fire && io.prefetchReq.bits.source.isShadowTier3
  )
}
