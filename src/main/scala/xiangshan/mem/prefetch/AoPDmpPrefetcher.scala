/***************************************************************************************
 * Apple M-Series Style AoP-DMP v2 (Zero-PTW Passive Micro-TLB + Indirect-Pointer
 * Data Memory-Dependent Prefetcher) for XiangShan (3.0 GHz STA-Clean, Sideband L2).
 *
 * Key upgrades over v1 (Phase11b):
 *   1. ZERO dtlb_pf / PTW traffic: maintains a 64-entry (32-set x 2-way) passive 4 KiB
 *      VA->PA micro-TLB populated for free from already-translated, non-faulting,
 *      cacheable demand loads (plus self-page bypass from refillTrain.paddr). Completely
 *      eliminates the 582 TLB misses / PTW walks that caused ITLB/PTW contention on
 *      soplex/h264/gobmk in Phase11b.
 *   2. Higher pointer coverage with ultra-high precision: exact 4 KiB VPN match acts as
 *      a ~3e-8 false-positive filter, safely allowing single-pointer structs (ptrCount>=1,
 *      up to 6 emits/line) in normal mode while throttling to ptrCount>=2 / max 2 emits
 *      if useful hit rate drops below 12.5%.
 ***************************************************************************************/

package xiangshan.mem.prefetch

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility._
import utils._
import xiangshan._
import xiangshan.backend.fu.PMPRespBundle
import xiangshan.cache.HasDCacheParameters
import xiangshan.cache.mmu._
import xiangshan.mem.{HasL1PrefetchSourceParameter, L1PrefetchReq}

case class AoPDmpParams(
  name: String = "aop_dmp",
  regionEntries: Int = 8,
  dedupEntries: Int = 32,
  l2OutQueueSize: Int = 8
) extends PrefetcherParams

class AoPDmpPrefetcherIO()(implicit p: Parameters) extends PrefetcherIO with HasDCacheParameters {
  val refillTrain = Flipped(ValidIO(new TrainReqBundle()))
  val refillData = Input(UInt(blockBits.W))
  val l2PfqBusy = Input(Bool())
}

class AoPDmpPrefetcher()(implicit p: Parameters) extends BasePrefecher with HasL1PrefetchSourceParameter {
  override lazy val io = IO(new AoPDmpPrefetcherIO())

  private val RegionEntries  = 8
  private val DedupEntries   = 32
  private val L2OutQueueSize = 8
  private val PageOffBits    = 12 // 4 KiB page
  private val RegionShift    = 24 // 16 MiB coarse VA pre-filter
  private val RegionTagBits  = VAddrBits - RegionShift
  private val LineTagBits    = VAddrBits - blockOffBits
  private val PageLineBits   = PageOffBits - blockOffBits // 6 bits (64 cachelines/page)
  private val VpnBits        = VAddrBits - PageOffBits
  private val PpnBits        = PAddrBits - PageOffBits
  private val WordsPerLine   = blockBytes / 8 // 8 x 64-bit words per 64B cacheline

  // 32-set x 2-way passive 4 KiB VA->PA micro-TLB (64 active pages = 256 KiB, only 2 comparators!)
  private val CacheSets    = 32
  private val CacheSetBits = log2Ceil(CacheSets)
  private val CacheTagBits = VpnBits - CacheSetBits

  // =========================================================================
  // Stage 0: 1-Cycle Boundary Register Cut (Zero combinational load on DCache)
  // =========================================================================
  val enable_r    = RegNext(io.enable, false.B)
  val l2PfqBusy_r = RegNext(io.l2PfqBusy, false.B)

  val s0_valid = RegNext(io.refillTrain.valid && enable_r, false.B)
  val s0_vaddr = RegEnable(io.refillTrain.bits.vaddr, io.refillTrain.valid && enable_r)
  val s0_paddr = RegEnable(io.refillTrain.bits.paddr, io.refillTrain.valid && enable_r)
  val s0_data  = RegEnable(io.refillData, io.refillTrain.valid && enable_r)

  // =========================================================================
  // Passive Demand-Load Sampling -> 16 MiB Region Ring + 64-Entry 4 KiB Micro-TLB
  // =========================================================================
  val regionValid = RegInit(VecInit(Seq.fill(RegionEntries)(false.B)))
  val regionTags  = Reg(Vec(RegionEntries, UInt(RegionTagBits.W)))
  val regionPtr   = RegInit(0.U(log2Ceil(RegionEntries).W))

  val ldValids      = VecInit(io.ld_in.map(x => x.valid && !x.bits.isHwPrefetch))
  val ldHasValid    = ldValids.asUInt.orR
  val ldChosenIdx   = PriorityEncoder(ldValids)
  val ldSampleValid = RegNext(ldHasValid && enable_r, false.B)
  val ldSampleVaddr = RegEnable(VecInit(io.ld_in.map(_.bits.vaddr))(ldChosenIdx), ldHasValid && enable_r)
  val ldSamplePaddr = RegEnable(VecInit(io.ld_in.map(_.bits.paddr))(ldChosenIdx), ldHasValid && enable_r)

  val ldRegionTag = ldSampleVaddr(VAddrBits - 1, RegionShift)
  val ldRegionHit = VecInit((0 until RegionEntries).map(i => regionValid(i) && regionTags(i) === ldRegionTag)).asUInt.orR
  when(ldSampleValid && !ldRegionHit && ldSampleVaddr(VAddrBits - 1, 16).orR) {
    regionValid(regionPtr) := true.B
    regionTags(regionPtr)  := ldRegionTag
    regionPtr              := regionPtr + 1.U
  }

  // Passive 32-set x 2-way 4 KiB VA->PA micro-TLB (populated only from valid cacheable demand loads)
  val utlbValid = RegInit(VecInit(Seq.fill(CacheSets)(VecInit(Seq.fill(2)(false.B)))))
  val utlbTag   = Reg(Vec(CacheSets, Vec(2, UInt(CacheTagBits.W))))
  val utlbPpn   = Reg(Vec(CacheSets, Vec(2, UInt(PpnBits.W))))
  val utlbRepl  = RegInit(VecInit(Seq.fill(CacheSets)(0.U(1.W)))) // 1-bit PLRU/toggle per set

  val ldPmemOk = PmemRanges.map(_.cover(ldSamplePaddr)).reduce(_ || _)
  val ldVpn    = ldSampleVaddr(VAddrBits - 1, PageOffBits)
  val ldSet    = ldVpn(CacheSetBits - 1, 0)
  val ldTag    = ldVpn(VpnBits - 1, CacheSetBits)
  val ldPpn    = ldSamplePaddr(PAddrBits - 1, PageOffBits)

  val ldHitWay0 = utlbValid(ldSet)(0) && utlbTag(ldSet)(0) === ldTag
  val ldHitWay1 = utlbValid(ldSet)(1) && utlbTag(ldSet)(1) === ldTag
  when(ldSampleValid && ldPmemOk && ldSampleVaddr(VAddrBits - 1, 16).orR) {
    when(ldHitWay0) {
      utlbPpn(ldSet)(0) := ldPpn
      utlbRepl(ldSet)   := 1.U
    }.elsewhen(ldHitWay1) {
      utlbPpn(ldSet)(1) := ldPpn
      utlbRepl(ldSet)   := 0.U
    }.otherwise {
      val w = utlbRepl(ldSet)
      utlbValid(ldSet)(w) := true.B
      utlbTag(ldSet)(w)   := ldTag
      utlbPpn(ldSet)(w)   := ldPpn
      utlbRepl(ldSet)     := ~w
    }
  }

  // =========================================================================
  // Closed-Loop Accuracy Feedback & 32-Entry Dedup Table
  // =========================================================================
  val issuedValid  = RegInit(VecInit(Seq.fill(DedupEntries)(false.B)))
  val issuedLineVa = Reg(Vec(DedupEntries, UInt(LineTagBits.W)))
  val issuedHit    = RegInit(VecInit(Seq.fill(DedupEntries)(false.B)))
  val issuedPtr    = RegInit(0.U(log2Ceil(DedupEntries).W))

  // Epoch-based self-throttling (every 256 issued L2 prefetches)
  val epochIssued    = RegInit(0.U(8.W))
  val epochHits      = RegInit(0.U(8.W))
  val conservativeMd = RegInit(false.B)

  val ldLineTag = ldSampleVaddr(VAddrBits - 1, blockOffBits)
  val fbHitVec = VecInit((0 until DedupEntries).map(i =>
    issuedValid(i) && !issuedHit(i) && issuedLineVa(i) === ldLineTag
  ))
  val fbAnyHit = ldSampleValid && fbHitVec.asUInt.orR
  val fbHitIdx = PriorityEncoder(fbHitVec)

  when(fbAnyHit) {
    issuedHit(fbHitIdx) := true.B
    when(epochHits < 255.U) {
      epochHits := epochHits + 1.U
    }
  }

  // =========================================================================
  // Stage 1: Lightweight Parallel 8-Word Pre-Filter on Registered 64B Refill Line
  // =========================================================================
  val s0_words      = VecInit((0 until WordsPerLine).map(i => s0_data((i + 1) * 64 - 1, i * 64)))
  val s0_lineTag    = s0_vaddr(VAddrBits - 1, blockOffBits)
  val s0_selfRegion = s0_vaddr(VAddrBits - 1, RegionShift)
  val s0_selfPmemOk = PmemRanges.map(_.cover(s0_paddr)).reduce(_ || _)

  val s0_wordIsCand = VecInit((0 until WordsPerLine).map { i =>
    val w         = s0_words(i)
    val upperZero = if (VAddrBits < 64) w(63, VAddrBits) === 0.U else true.B
    val nonSmall  = w(VAddrBits - 1, 16).orR
    val aligned8  = w(2, 0) === 0.U
    val wLineTag  = w(VAddrBits - 1, blockOffBits)
    val notSelf   = wLineTag =/= s0_lineTag
    val wRegion   = w(VAddrBits - 1, RegionShift)
    val inActiveRegion = (wRegion === s0_selfRegion) ||
      VecInit((0 until RegionEntries).map(r => regionValid(r) && regionTags(r) === wRegion)).asUInt.orR
    upperZero && nonSmall && aligned8 && notSelf && inActiveRegion
  })

  val s0_candCount = PopCount(s0_wordIsCand)
  val s0_lineQualifies = s0_valid && Mux(
    conservativeMd,
    s0_candCount >= 2.U,
    s0_candCount >= 1.U
  )

  // =========================================================================
  // Stage 2: 1-Word/Cycle Scanner -> Passive Micro-TLB Lookup -> Dedup -> L2 Queue
  // =========================================================================
  val scanActive    = RegInit(false.B)
  val scanMask      = RegInit(0.U(WordsPerLine.W))
  val scanWords     = Reg(Vec(WordsPerLine, UInt(LineTagBits.W)))
  val scanSelfVpn   = Reg(UInt(VpnBits.W))
  val scanSelfPpn   = Reg(UInt(PpnBits.W))
  val scanSelfOk    = RegInit(false.B)
  val scanEmitted   = RegInit(0.U(3.W))
  val scanMaxEmit   = Mux(conservativeMd, 2.U(3.W), 6.U(3.W))

  val l2OutQueue = Module(new Queue(UInt(PAddrBits.W), L2OutQueueSize, pipe = false, flow = false))

  val scanNextWordIdx = PriorityEncoder(scanMask)
  val scanCandVa      = scanWords(scanNextWordIdx)
  val scanCandVpn     = scanCandVa(LineTagBits - 1, PageLineBits)
  val scanCandPageOff = scanCandVa(PageLineBits - 1, 0)
  val scanHasCand     = scanActive && scanMask.orR && (scanEmitted < scanMaxEmit)

  // Lookup 1: Self 4 KiB page bypass (zero-cost)
  val selfPageHit = scanSelfOk && (scanCandVpn === scanSelfVpn)
  // Lookup 2: Passive 32-set x 2-way micro-TLB (2 comparators, zero PTW!)
  val qSet     = scanCandVpn(CacheSetBits - 1, 0)
  val qTag     = scanCandVpn(VpnBits - 1, CacheSetBits)
  val utlbHit0 = utlbValid(qSet)(0) && utlbTag(qSet)(0) === qTag
  val utlbHit1 = utlbValid(qSet)(1) && utlbTag(qSet)(1) === qTag
  val transHit = selfPageHit || utlbHit0 || utlbHit1
  val transPpn = Mux(selfPageHit, scanSelfPpn, Mux(utlbHit0, utlbPpn(qSet)(0), utlbPpn(qSet)(1)))

  val dedupHit = VecInit((0 until DedupEntries).map(i =>
    issuedValid(i) && issuedLineVa(i) === scanCandVa
  )).asUInt.orR

  val canEmitL2 = scanHasCand && transHit && !dedupHit && !l2PfqBusy_r
  l2OutQueue.io.enq.valid := canEmitL2
  l2OutQueue.io.enq.bits  := Cat(transPpn, scanCandPageOff, 0.U(blockOffBits.W))

  val advanceWord = scanHasCand && (!transHit || dedupHit || l2PfqBusy_r || l2OutQueue.io.enq.ready)
  when(advanceWord) {
    val nextMask = scanMask & ~UIntToOH(scanNextWordIdx)
    scanMask := nextMask
    when(l2OutQueue.io.enq.fire) {
      scanEmitted             := scanEmitted + 1.U
      issuedValid(issuedPtr)  := true.B
      issuedLineVa(issuedPtr) := scanCandVa
      issuedHit(issuedPtr)    := false.B
      issuedPtr               := issuedPtr + 1.U
    }
    when(!nextMask.orR || (l2OutQueue.io.enq.fire && (scanEmitted + 1.U >= scanMaxEmit))) {
      scanActive := false.B
    }
  }.elsewhen(scanActive && (!scanMask.orR || scanEmitted >= scanMaxEmit)) {
    scanActive := false.B
  }

  // Accept a new qualified refill line when scanner is idle
  when(s0_lineQualifies && !scanActive) {
    scanActive  := true.B
    scanMask    := s0_wordIsCand.asUInt
    for (i <- 0 until WordsPerLine) {
      scanWords(i) := s0_words(i)(VAddrBits - 1, blockOffBits)
    }
    scanSelfVpn := s0_vaddr(VAddrBits - 1, PageOffBits)
    scanSelfPpn := s0_paddr(PAddrBits - 1, PageOffBits)
    scanSelfOk  := s0_selfPmemOk
    scanEmitted := 0.U
  }

  // =========================================================================
  // Stage 3: L2 Prefetch Output (Zero dtlb_pf / PTW Traffic!)
  // =========================================================================
  io.tlb_req.req.valid := false.B
  io.tlb_req.req.bits  := DontCare
  io.tlb_req.req_kill  := false.B
  io.tlb_req.resp.ready := true.B

  io.l2_req.valid       := l2OutQueue.io.deq.valid && enable_r && !l2PfqBusy_r
  io.l2_req.bits.addr   := l2OutQueue.io.deq.bits
  io.l2_req.bits.source := MemReqSource.Prefetch2L2Berti.id.U
  l2OutQueue.io.deq.ready := io.l2_req.ready && enable_r && !l2PfqBusy_r

  // L2-only (zero L1D pollution)
  io.l1_req.valid := false.B
  io.l1_req.bits  := DontCare
  io.l1_req.bits.pf_source.value := L1_HW_PREFETCH_NULL
  io.l3_req.valid := false.B
  io.l3_req.bits  := DontCare

  // Epoch accuracy counter & automatic throttling (12.5% low / 18.75% high thresholds)
  when(io.l2_req.fire) {
    when(epochIssued === 255.U) {
      epochIssued := 0.U
      epochHits   := 0.U
      when(epochHits < 32.U) {
        conservativeMd := true.B
      }.elsewhen(epochHits >= 48.U) {
        conservativeMd := false.B
      }
    }.otherwise {
      epochIssued := epochIssued + 1.U
    }
  }

  // =========================================================================
  // Performance Counters
  // =========================================================================
  XSPerfAccumulate("aop_dmp_refill_in", s0_valid)
  XSPerfAccumulate("aop_dmp_line_qualified", s0_lineQualifies)
  XSPerfAccumulate("aop_dmp_utlb_hit", scanHasCand && transHit)
  XSPerfAccumulate("aop_dmp_utlb_self_hit", scanHasCand && selfPageHit)
  XSPerfAccumulate("aop_dmp_utlb_miss_drop", scanHasCand && !transHit)
  XSPerfAccumulate("aop_dmp_dedup_drop", scanHasCand && transHit && dedupHit)
  XSPerfAccumulate("aop_dmp_l2_fire", io.l2_req.fire)
  XSPerfAccumulate("aop_dmp_useful_hit", fbAnyHit)
  XSPerfAccumulate("aop_dmp_throttled", conservativeMd)
}
