/***************************************************************************************
 * Apple M-Series Style AoP-DMP (Array-of-Pointers & Indirect-Pointer Data
 * Memory-Dependent Prefetcher) for XiangShan (3.0 GHz STA-Clean, Sideband L2 Prefetch).
 *
 * Scans 64B DCache refill payloads off the critical path (1-cycle FF cut) for valid
 * user-space virtual pointers targeting active 16 MiB heap/data VA regions, deduplicates
 * candidate pointer cachelines, translates via dedicated dtlb_pf + PMP safety gate, and
 * emits L2 prefetches with closed-loop accuracy throttling.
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
  pcConfEntries: Int = 32,
  dedupEntries: Int = 32,
  candQueueSize: Int = 16,
  l2OutQueueSize: Int = 8
) extends PrefetcherParams

class AoPDmpPrefetcherIO()(implicit p: Parameters) extends PrefetcherIO {
  val refillTrain = Flipped(ValidIO(new TrainReqBundle()))
  val refillData = Input(UInt(blockBits.W))
  val l2PfqBusy = Input(Bool())
}

class AoPDmpPrefetcher()(implicit p: Parameters) extends BasePrefecher with HasL1PrefetchSourceParameter {
  override lazy val io = IO(new AoPDmpPrefetcherIO())
  override def name: String = "aop_dmp"

  private val RegionEntries = 8
  private val PcConfEntries = 32
  private val DedupEntries = 32
  private val CandQueueSize = 16
  private val L2OutQueueSize = 8
  private val RegionShift = 24 // 16 MiB virtual address region granularity
  private val RegionTagBits = VAddrBits - RegionShift
  private val LineTagBits = VAddrBits - blockOffBits
  private val PcIdxBits = log2Ceil(PcConfEntries)
  private val WordsPerLine = blockBytes / 8 // 8 x 64-bit words per 64B cacheline

  // =========================================================================
  // Stage 0: 1-Cycle Boundary Register Cut (Zero combinational load on DCache)
  // =========================================================================
  val enable_r = RegNext(io.enable, false.B)
  val l2PfqBusy_r = RegNext(io.l2PfqBusy, false.B)

  val s0_valid = RegNext(io.refillTrain.valid && enable_r, false.B)
  val s0_vaddr = RegEnable(io.refillTrain.bits.vaddr, io.refillTrain.valid && enable_r)
  val s0_pc    = RegEnable(io.refillTrain.bits.pc, io.refillTrain.valid && enable_r)
  val s0_data  = RegEnable(io.refillData, io.refillTrain.valid && enable_r)

  // =========================================================================
  // Active 16 MiB Demand-Load VA Region Ring (eliminates FP / integer false positives)
  // =========================================================================
  val regionValid = RegInit(VecInit(Seq.fill(RegionEntries)(false.B)))
  val regionTags  = Reg(Vec(RegionEntries, UInt(RegionTagBits.W)))
  val regionPtr   = RegInit(0.U(log2Ceil(RegionEntries).W))

  // Sample first valid demand load per cycle for active VA region tracking & feedback
  val ldValids = VecInit(io.ld_in.map(x => x.valid && !x.bits.isHwPrefetch))
  val ldHasValid = ldValids.asUInt.orR
  val ldChosenIdx = PriorityEncoder(ldValids)
  val ldSampleValid = RegNext(ldHasValid && enable_r, false.B)
  val ldSampleVaddr = RegEnable(io.ld_in(ldChosenIdx).bits.vaddr, ldHasValid && enable_r)

  val ldRegionTag = ldSampleVaddr(VAddrBits - 1, RegionShift)
  val ldRegionHit = VecInit((0 until RegionEntries).map(i => regionValid(i) && regionTags(i) === ldRegionTag)).asUInt.orR
  when(ldSampleValid && !ldRegionHit && ldSampleVaddr(VAddrBits - 1, 16).orR) {
    regionValid(regionPtr) := true.B
    regionTags(regionPtr) := ldRegionTag
    regionPtr := regionPtr + 1.U
  }

  // =========================================================================
  // Closed-Loop Accuracy Feedback & PC Confidence Table
  // =========================================================================
  // Track recently issued DMP prefetch VA cachelines to measure useful demand hits
  val issuedValid  = RegInit(VecInit(Seq.fill(DedupEntries)(false.B)))
  val issuedLineVa = Reg(Vec(DedupEntries, UInt(LineTagBits.W)))
  val issuedPcIdx  = Reg(Vec(DedupEntries, UInt(PcIdxBits.W)))
  val issuedHit    = RegInit(VecInit(Seq.fill(DedupEntries)(false.B)))
  val issuedPtr    = RegInit(0.U(log2Ceil(DedupEntries).W))

  val pcConf = RegInit(VecInit(Seq.fill(PcConfEntries)(1.U(2.W))))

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
    val hitPc = issuedPcIdx(fbHitIdx)
    when(pcConf(hitPc) < 3.U) {
      pcConf(hitPc) := pcConf(hitPc) + 1.U
    }
    when(epochHits < 255.U) {
      epochHits := epochHits + 1.U
    }
  }

  // =========================================================================
  // Stage 1: Parallel 8-Word Pointer Filter on Registered 64B Refill Line
  // =========================================================================
  val s0_words = VecInit((0 until WordsPerLine).map(i => s0_data((i + 1) * 64 - 1, i * 64)))
  val s0_lineTag = s0_vaddr(VAddrBits - 1, blockOffBits)
  val s0_selfRegion = s0_vaddr(VAddrBits - 1, RegionShift)
  val s0_pcIdx = s0_pc(PcIdxBits + 1, 2) ^ s0_pc(PcIdxBits + 7, 8)
  val s0_pcConf = pcConf(s0_pcIdx)

  val s0_wordIsPtr = VecInit((0 until WordsPerLine).map { i =>
    val w = s0_words(i)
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

  val s0_ptrCount = PopCount(s0_wordIsPtr)
  val s0_lineQualifies = s0_valid && Mux(
    conservativeMd,
    (s0_ptrCount >= 3.U) || (s0_ptrCount >= 1.U && s0_pcConf === 3.U),
    (s0_ptrCount >= 2.U) || (s0_ptrCount >= 1.U && s0_pcConf >= 2.U)
  )

  // =========================================================================
  // Stage 2: 1-Word/Cycle Sequential Drainer -> Dedup -> Candidate VA Queue
  // =========================================================================
  val scanActive   = RegInit(false.B)
  val scanMask     = RegInit(0.U(WordsPerLine.W))
  val scanWords    = Reg(Vec(WordsPerLine, UInt(LineTagBits.W)))
  val scanPcIdx    = Reg(UInt(PcIdxBits.W))
  val scanEmitted  = RegInit(0.U(3.W))
  val scanMaxEmit  = Mux(conservativeMd, 1.U(3.W), 4.U(3.W))

  val candQueue = Module(new Queue(new Bundle {
    val lineVa = UInt(LineTagBits.W)
    val pcIdx  = UInt(PcIdxBits.W)
  }, CandQueueSize, pipe = false, flow = false))

  // Dedup check against recently issued/enqueued DMP cachelines
  val scanNextWordIdx = PriorityEncoder(scanMask)
  val scanCandVa = scanWords(scanNextWordIdx)
  val scanHasCand = scanActive && scanMask.orR && (scanEmitted < scanMaxEmit)

  val dedupHit = VecInit((0 until DedupEntries).map(i =>
    issuedValid(i) && issuedLineVa(i) === scanCandVa
  )).asUInt.orR

  candQueue.io.enq.valid := scanHasCand && !dedupHit
  candQueue.io.enq.bits.lineVa := scanCandVa
  candQueue.io.enq.bits.pcIdx := scanPcIdx

  when(scanHasCand && (dedupHit || candQueue.io.enq.ready)) {
    val nextMask = scanMask & ~UIntToOH(scanNextWordIdx)
    scanMask := nextMask
    when(!dedupHit && candQueue.io.enq.ready) {
      scanEmitted := scanEmitted + 1.U
      // Record in dedup / feedback table on enqueue
      issuedValid(issuedPtr) := true.B
      issuedLineVa(issuedPtr) := scanCandVa
      issuedPcIdx(issuedPtr) := scanPcIdx
      issuedHit(issuedPtr) := false.B
      issuedPtr := issuedPtr + 1.U
    }
    when(!nextMask.orR || (!dedupHit && (scanEmitted + 1.U >= scanMaxEmit))) {
      scanActive := false.B
    }
  }.elsewhen(scanActive && (!scanMask.orR || scanEmitted >= scanMaxEmit)) {
    scanActive := false.B
  }

  // Accept a new qualified refill line when drainer is idle
  when(s0_lineQualifies && !scanActive) {
    scanActive := true.B
    scanMask := s0_wordIsPtr.asUInt
    for (i <- 0 until WordsPerLine) {
      scanWords(i) := s0_words(i)(VAddrBits - 1, blockOffBits)
    }
    scanPcIdx := s0_pcIdx
    scanEmitted := 0.U
  }

  // =========================================================================
  // Stage 3: Dedicated dtlb_pf Translation -> PMP Safety Gate -> L2 Prefetch
  // =========================================================================
  val l2OutQueue = Module(new Queue(UInt(PAddrBits.W), L2OutQueueSize, pipe = false, flow = false))

  // Leave >= 2 slots in l2OutQueue for 2 in-flight TLB/PMP pipeline stages
  val canIssueTlb = enable_r && !l2PfqBusy_r && (l2OutQueue.io.count < (L2OutQueueSize - 2).U)
  candQueue.io.deq.ready := io.tlb_req.req.ready && canIssueTlb

  io.tlb_req.req.valid := candQueue.io.deq.valid && canIssueTlb
  io.tlb_req.req.bits.vaddr := Cat(candQueue.io.deq.bits.lineVa, 0.U(blockOffBits.W))
  io.tlb_req.req.bits.cmd := TlbCmd.read
  io.tlb_req.req.bits.isPrefetch := true.B
  io.tlb_req.req.bits.size := 3.U
  io.tlb_req.req.bits.kill := false.B
  io.tlb_req.req.bits.no_translate := false.B
  io.tlb_req.req.bits.fullva := 0.U
  io.tlb_req.req.bits.checkfullva := false.B
  io.tlb_req.req.bits.memidx := DontCare
  io.tlb_req.req.bits.debug := DontCare
  io.tlb_req.req.bits.hlvx := DontCare
  io.tlb_req.req.bits.hyperinst := DontCare
  io.tlb_req.req.bits.pmp_addr := DontCare
  io.tlb_req.req.bits.frm_mabuf := DontCare
  io.tlb_req.resp.ready := true.B
  io.tlb_req.req_kill := false.B

  // s2: TLB response arrives; s3: PMP response aligns with registered TLB response
  val s3_tlb_resp_fire = RegNext(io.tlb_req.resp.fire, false.B)
  val s3_tlb_resp = RegEnable(io.tlb_req.resp.bits, io.tlb_req.resp.valid)
  val s3_pmp_resp = io.pmp_resp

  val s3_update_valid = s3_tlb_resp_fire && !s3_tlb_resp.miss
  val s3_drop = s3_update_valid && (
    !PmemRanges.map(_.cover(s3_tlb_resp.paddr.head)).reduce(_ || _) ||
    s3_tlb_resp.excp.head.pf.ld || s3_tlb_resp.excp.head.gpf.ld || s3_tlb_resp.excp.head.af.ld ||
    s3_pmp_resp.mmio || Pbmt.isUncache(s3_tlb_resp.pbmt.head) ||
    s3_pmp_resp.ld
  )

  l2OutQueue.io.enq.valid := s3_update_valid && !s3_drop
  l2OutQueue.io.enq.bits  := Cat(s3_tlb_resp.paddr.head(PAddrBits - 1, blockOffBits), 0.U(blockOffBits.W))

  io.l2_req.valid := l2OutQueue.io.deq.valid && enable_r
  io.l2_req.bits.addr := l2OutQueue.io.deq.bits
  io.l2_req.bits.source := MemReqSource.Prefetch2L2Unknown.id.U
  l2OutQueue.io.deq.ready := io.l2_req.ready && enable_r

  // L2-only for Phase11a (zero L1D pollution risk)
  io.l1_req.valid := false.B
  io.l1_req.bits := DontCare
  io.l1_req.bits.pf_source.value := L1_HW_PREFETCH_NULL
  io.l3_req.valid := false.B
  io.l3_req.bits := DontCare

  // Epoch accuracy counter & automatic throttling update
  when(io.l2_req.fire) {
    when(epochIssued === 255.U) {
      epochIssued := 0.U
      epochHits := 0.U
      when(epochHits < 8.U) {
        conservativeMd := true.B
      }.elsewhen(epochHits >= 16.U) {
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
  XSPerfAccumulate("aop_dmp_cand_enq", candQueue.io.enq.fire)
  XSPerfAccumulate("aop_dmp_dedup_drop", scanHasCand && dedupHit)
  XSPerfAccumulate("aop_dmp_tlb_req", io.tlb_req.req.fire)
  XSPerfAccumulate("aop_dmp_tlb_miss", io.tlb_req.resp.fire && io.tlb_req.resp.bits.miss)
  XSPerfAccumulate("aop_dmp_pmp_or_excp_drop", s3_drop)
  XSPerfAccumulate("aop_dmp_l2_fire", io.l2_req.fire)
  XSPerfAccumulate("aop_dmp_useful_hit", fbAnyHit)
  XSPerfAccumulate("aop_dmp_throttled", conservativeMd)
}
