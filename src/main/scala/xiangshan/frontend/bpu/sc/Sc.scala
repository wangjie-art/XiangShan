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

package xiangshan.frontend.bpu.sc

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import scala.math.min
import utility.ChiselDB
import utility.DataHoldBypass
import utility.ParallelSingedExpandingAdd
import utility.XSError
import utility.XSPerfAccumulate
import utility.XSPerfSeqAccumulate
import utility.sram.SRAMTemplate
import xiangshan.frontend.bpu.BasePredictor
import xiangshan.frontend.bpu.BasePredictorIO
import xiangshan.frontend.bpu.FoldedHistoryInfo
import xiangshan.frontend.bpu.Prediction
import xiangshan.frontend.bpu.SaturateCounter
import xiangshan.frontend.bpu.ScTableInfo
import xiangshan.frontend.bpu.history.commonhr.CommonHREntry
import xiangshan.frontend.bpu.history.phr.PhrAllFoldedHistories
import xiangshan.frontend.bpu.semantage.SpeToScIO
import xiangshan.frontend.bpu.tage.{TakenCounter => TageTakenCounter}

/**
 * This module is the implementation of the Statistical Corrector.
 */
class Sc(implicit p: Parameters) extends BasePredictor with HasScParameters with Helpers {

  class ScIO(implicit p: Parameters) extends BasePredictorIO with HasScParameters {
    val mbtbResult: Vec[Valid[Prediction]] = Input(Vec(NumBtbResultEntries, Valid(new Prediction)))
    val providerTakenCtrs: Vec[Valid[SaturateCounter]] =
      Input(Vec(NumBtbResultEntries, Valid(TageTakenCounter()))) // s2 stage tage info
    val foldedPathHist:      PhrAllFoldedHistories = Input(new PhrAllFoldedHistories(AllFoldedHistoryInfo))
    val imli:                UInt                  = Input(UInt(ImliHistoryLength.W))
    val commonHR:            CommonHREntry         = Input(new CommonHREntry())
    val trainFoldedPathHist: PhrAllFoldedHistories = Input(new PhrAllFoldedHistories(AllFoldedHistoryInfo))
    val fromSpe:             SpeToScIO             = Input(new SpeToScIO)
    val scTakenMask:         Vec[Bool]             = Output(Vec(NumBtbResultEntries, Bool()))
    val scUsed:              Vec[Bool]             = Output(Vec(NumBtbResultEntries, Bool()))
    val meta:                ScMeta                = Output(new ScMeta())
  }
  val io: ScIO = IO(new ScIO)

  /*
   * stage control signals
   */
  private val s0_fire = io.stageCtrl.s0_fire && io.enable
  private val s1_fire = io.stageCtrl.s1_fire && io.enable
  private val s2_fire = io.stageCtrl.s2_fire && io.enable

  /*
   *  instantiate tables
   */
  private val pathTable = PathTableInfos.zipWithIndex.map { case (info, i) =>
    Module(new ScTable(info.NumSets, NumWays, "pathTable", i) with PathTableHelper {
      override protected def TableInfo: ScTableInfo = info
    })
  }

  private val globalTable = GlobalTableInfos.zipWithIndex.map { case (info, i) =>
    Module(new ScTable(info.NumSets, NumWays, "globalTable", i) with CommonTableHelper {
      override protected def TableInfo: ScTableInfo = info
    })
  }

  private val bwTable = BackwardTableInfos.zipWithIndex.map { case (info, i) =>
    Module(new ScTable(info.NumSets, NumWays, "bwTable", i) with CommonTableHelper {
      override protected def TableInfo: ScTableInfo = info
    })
  }
  private val imliTable = Module(new ScTable(ImliTableInfo.NumSets, NumWays, "imliTable", 0) with CommonTableHelper {
    override protected def TableInfo: ScTableInfo = ImliTableInfo
  })

  private val biasTable =
    Module(new ScTable(BiasTableInfo.NumSets, BiasTableNumWays, "biasTable", 0) with BiasTableHelper {
      override protected def TableInfo: ScTableInfo = BiasTableInfo
    })

  // Phase 4fix11a: Native Semantic-SC tables (first-class 1:1 citizens in SC summation & synchronous training)
  private val semCrcuTable =
    Module(new ScTable(SemCrcuTableInfo.NumSets, NumWays, "semCrcuTable", 0) with CommonTableHelper {
      override protected def TableInfo: ScTableInfo = SemCrcuTableInfo
    })
  private val semPpuPredSram = Seq.tabulate(NumBanks) { b =>
    Module(new SRAMTemplate(
      new ScEntry(),
      set = SemPpuTableInfo.NumSets,
      way = NumWays,
      singlePort = false,
      shouldReset = true,
      holdRead = true,
      bypassWrite = true,
      withClockGate = true,
      hasMbist = hasMbist,
      hasSramCtl = hasSramCtl,
      suffix = Option(s"bpu_sc_semPpuPred_b$b")
    ))
  }
  private val semPpuTrainSram = Seq.tabulate(NumBanks) { b =>
    Module(new SRAMTemplate(
      new ScEntry(),
      set = SemPpuTableInfo.NumSets,
      way = NumWays,
      singlePort = false,
      shouldReset = true,
      holdRead = true,
      bypassWrite = true,
      withClockGate = true,
      hasMbist = hasMbist,
      hasSramCtl = hasSramCtl,
      suffix = Option(s"bpu_sc_semPpuTrain_b$b")
    ))
  }

  private val scThreshold = RegInit(VecInit.tabulate(NumWays)(_ => ThresholdCounter.Init))

  io.sramResetDone := (
    pathTable.map(_.io.sramResetDone) ++
      globalTable.map(_.io.sramResetDone) ++
      bwTable.map(_.io.sramResetDone) ++
      semPpuPredSram.map(_.io.resetDone) ++
      semPpuTrainSram.map(_.io.resetDone) :+
      imliTable.io.sramResetDone :+
      biasTable.io.sramResetDone :+
      semCrcuTable.io.sramResetDone
  ).reduce(_ && _)

  /*
   * ghr stage ctrl signals
   */
  private val s0_commonHR      = io.commonHR
  private val s1_commonHRValid = RegEnable(s0_commonHR.valid, s0_fire)

  /*
   *  predict pipeline stage 0
   */
  private val s0_startPc  = io.startPc.unGuard
  private val s0_bankMask = getBankMask(s0_startPc)
  private val s0_pathIdx = PathTableInfos.zip(pathTable).map { case (info, table) =>
    table.getPathTableIdx(
      s0_startPc,
      new FoldedHistoryInfo(info.HistoryLength, min(info.HistoryLength, log2Ceil(info.NumSets))),
      io.foldedPathHist
    )
  }

  private val s1_pathIdx = s0_pathIdx.map(RegEnable(_, s0_fire)) // for debug
  private val s2_pathIdx = s1_pathIdx.map(RegEnable(_, s1_fire)) // for debug

  private val s0_globalIdx = GlobalTableInfos.zip(globalTable).map { case (info, table) =>
    table.getTableIdx(s0_startPc, s0_commonHR.ghr(info.HistoryLength - 1, 0))
  }

  private val s1_globalIdx = s0_globalIdx.map(RegEnable(_, s0_fire)) // for debug
  private val s2_globalIdx = s1_globalIdx.map(RegEnable(_, s1_fire)) // for debug

  private val s0_imliIdx = imliTable.getTableIdx(s0_startPc, io.imli)
  private val s1_imliIdx = RegEnable(s0_imliIdx, s0_fire) // for debug
  private val s2_imliIdx = RegEnable(s1_imliIdx, s1_fire) // for debug

  private val s0_biasIdx = biasTable.getBiasTableIdx(s0_startPc)
  private val s1_biasIdx = RegEnable(s0_biasIdx, s0_fire) // for debug
  private val s2_biasIdx = RegEnable(s1_biasIdx, s1_fire) // for debug

  private val s0_bwIdx = BackwardTableInfos.zip(bwTable).map { case (info, table) =>
    table.getTableIdx(s0_startPc, s0_commonHR.bw(info.HistoryLength - 1, 0))
  }
  private val s1_bwIdx = s0_bwIdx.map(RegEnable(_, s0_fire)) // for debug
  private val s2_bwIdx = s1_bwIdx.map(RegEnable(_, s1_fire)) // for debug

  pathTable.zip(s0_pathIdx).foreach { case (table, idx) =>
    table.io.predictReadReq.valid         := s0_fire && PathEnable.B
    table.io.predictReadReq.bits.setIdx   := idx
    table.io.predictReadReq.bits.bankMask := s0_bankMask
  }

  globalTable.zip(s0_globalIdx).foreach { case (table, idx) =>
    table.io.predictReadReq.valid := s0_fire && s0_commonHR.valid && GlobalEnable.B // if ghr invalid not request global table
    table.io.predictReadReq.bits.setIdx   := idx
    table.io.predictReadReq.bits.bankMask := s0_bankMask
  }

  bwTable.zip(s0_bwIdx).foreach { case (table, idx) =>
    table.io.predictReadReq.valid         := s0_fire && s0_commonHR.valid && BWEnable.B
    table.io.predictReadReq.bits.setIdx   := idx
    table.io.predictReadReq.bits.bankMask := s0_bankMask
  }

  imliTable.io.predictReadReq.valid         := s0_fire && ImliEnable.B
  imliTable.io.predictReadReq.bits.setIdx   := s0_imliIdx
  imliTable.io.predictReadReq.bits.bankMask := s0_bankMask

  biasTable.io.predictReadReq.valid         := s0_fire && BiasEnable.B
  biasTable.io.predictReadReq.bits.setIdx   := s0_biasIdx
  biasTable.io.predictReadReq.bits.bankMask := s0_bankMask

  private val s0_semCrcuValid = SemEnable.B && io.fromSpe.enable && io.fromSpe.s0_hasCrcuFlowCtx
  private val s0_semCrcuIdx   = semCrcuTable.getTableIdx(s0_startPc, io.fromSpe.s0_crcuFlowFeat)
  private val s1_semCrcuValid = RegEnable(s0_semCrcuValid, false.B, s0_fire)
  private val s2_semCrcuValid = RegEnable(s1_semCrcuValid, false.B, s1_fire)
  private val s1_semCrcuIdx   = RegEnable(s0_semCrcuIdx, s0_fire)
  private val s2_semCrcuIdx   = RegEnable(s1_semCrcuIdx, s1_fire)

  semCrcuTable.io.predictReadReq.valid         := s0_fire && s0_semCrcuValid
  semCrcuTable.io.predictReadReq.bits.setIdx   := s0_semCrcuIdx
  semCrcuTable.io.predictReadReq.bits.bankMask := s0_bankMask

  /*
   *  predict pipeline stage 1
   *  calculate each ctr's percsum
   */
  private val s1_startPc  = RegEnable(s0_startPc, s0_fire)
  private val s1_bankMask = RegEnable(s0_bankMask, s0_fire)
  private val s1_pathResp = Mux(
    PathEnable.B,
    VecInit(pathTable.map(_.io.predictReadResp)),
    VecInit.fill(NumPathTables)(VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry())))
  )
  // if s0_commonHR invalid, global table resp is also invalid
  private val s1_globalResp = Mux(
    s1_commonHRValid && GlobalEnable.B,
    VecInit(globalTable.map(_.io.predictReadResp)),
    VecInit.fill(NumGlobalTables)(VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry())))
  )

  private val s1_bwResp = Mux(
    s1_commonHRValid && BWEnable.B,
    VecInit(bwTable.map(_.io.predictReadResp)),
    VecInit.fill(NumBWTables)(VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry())))
  )

  private val s1_imliResp = Mux(
    ImliEnable.B,
    imliTable.io.predictReadResp,
    VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry()))
  )

  private val s1_biasResp = Mux(
    BiasEnable.B,
    biasTable.io.predictReadResp,
    VecInit.fill(BiasTableNumWays)(0.U.asTypeOf(new ScEntry()))
  )

  private val s1_mergeResp = VecInit(s1_pathResp ++ s1_globalResp ++ s1_bwResp ++ Seq(s1_imliResp))

  private val s1_pathPercsum =
    VecInit.tabulate(NumWays)(w => s1_pathResp.map(entry => getPercsum(entry(w).ctr.value)).reduce(_ +& _))

  private val s1_globalPercsum =
    VecInit.tabulate(NumWays)(w => s1_globalResp.map(entry => getPercsum(entry(w).ctr.value)).reduce(_ +& _))

  private val s1_bwPercsum =
    VecInit.tabulate(NumWays)(w => s1_bwResp.map(entry => getPercsum(entry(w).ctr.value)).reduce(_ +& _))

  private val s1_imliPercsum = VecInit(s1_imliResp.map(entry => getPercsum(entry.ctr.value)))
  private val s1_biasPercsum = VecInit(s1_biasResp.map(entry => getPercsum(entry.ctr.value)))
  // Phase 4fix14a: Keep CRCU confidence-gate (|ctr| >= 8) to eliminate noise, track raw sign separately for true telemetry
  private val s1_semCrcuRawTaken = VecInit(semCrcuTable.io.predictReadResp.map(_.ctr.value >= 0.S))
  private val s1_semCrcuPercsum = VecInit(semCrcuTable.io.predictReadResp.map { entry =>
    val ctr    = entry.ctr.value
    val strong = (ctr >= 8.S) || (ctr <= (-9).S)
    Mux(s1_semCrcuValid && strong, getPercsum(ctr), 0.S((CtrWidth + 1).W))
  })

  // S1: Read native 512-set Semantic-SC PPU provenance table using dedicated 9-bit setIdx (no extra t0_bankConflict)
  private val semPpuSetIdxWidth = log2Ceil(SemPpuTableInfo.NumSets)
  private val semPpuAddrFields  = generateAddrField(Option(semPpuSetIdxWidth))
  private val s1_semBrOpHitMask  = Mux(SemEnable.B && io.fromSpe.enable, io.fromSpe.s1_brOpHitMask, 0.U(NumWays.W))
  private val s1_semLoadDepMask = Mux(SemEnable.B && io.fromSpe.enable, io.fromSpe.s1_loadDepMask, 0.U(NumWays.W))
  private val s1_semPpuValid    = s1_semBrOpHitMask.orR
  private val s1_semPpuIdx = semPpuAddrFields.extract("setIdx", s1_startPc) ^
    computeFoldedHist(io.fromSpe.s1_ppuFeat, semPpuSetIdxWidth)(SemPpuTableInfo.HistoryLength)
  semPpuPredSram.zipWithIndex.foreach { case (bank, bankIdx) =>
    bank.io.r.req.valid       := s1_fire && s1_semPpuValid && s1_bankMask(bankIdx)
    bank.io.r.req.bits.setIdx := s1_semPpuIdx
  }

  /*
   *  predict pipeline stage 2
   *  match entries and calculate final percSum
   */
  private val s2_startPc = RegEnable(s1_startPc, s1_fire)

  private val s2_biasPercsum = VecInit(s1_biasPercsum.map(RegEnable(_, s1_fire)))

  private val s2_bwPercsum       = VecInit(s1_bwPercsum.map(RegEnable(_, s1_fire)))
  private val s2_imliPercsum     = VecInit(s1_imliPercsum.map(RegEnable(_, s1_fire)))
  private val s2_pathPercsum     = VecInit(s1_pathPercsum.map(RegEnable(_, s1_fire)))
  private val s2_globalPercsum   = VecInit(s1_globalPercsum.map(RegEnable(_, s1_fire)))
  private val s2_semCrcuPercsum  = VecInit(s1_semCrcuPercsum.map(RegEnable(_, s1_fire)))
  private val s2_semCrcuRawTaken = RegEnable(s1_semCrcuRawTaken, s1_fire)

  private val s2_semBankMask    = RegEnable(s1_bankMask, s1_fire)
  private val s2_semBrOpHitMask  = RegEnable(s1_semBrOpHitMask, 0.U(NumWays.W), s1_fire)
  private val s2_semLoadDepMask = RegEnable(s1_semLoadDepMask, 0.U(NumWays.W), s1_fire)
  private val s2_semPpuIdx      = RegEnable(s1_semPpuIdx, s1_fire)
  private val s2_semPpuResp = DataHoldBypass(
    Mux1H(s2_semBankMask, semPpuPredSram.map(_.io.r.resp.data)),
    RegNext(s1_fire && s1_semPpuValid, init = false.B)
  )
  // Phase 6a: Cost-Aware Load-Chain SPE PPU (1.5x weight when strong |ctr|>=8 on high-penalty Load-Dependent branches)
  private val s2_semPpuPercsum = VecInit.tabulate(NumWays) { w =>
    val ctr      = s2_semPpuResp(w).ctr.value
    val basePpu  = getPercsum(ctr)
    val strong   = (ctr >= 8.S) || (ctr <= (-9).S)
    val boostPpu = basePpu +& (basePpu >> 1).asSInt
    val effPpu   = Mux(s2_semLoadDepMask(w) && strong, boostPpu, basePpu.pad(CtrWidth + 2))
    Mux(s2_semBrOpHitMask(w), effPpu, 0.S((CtrWidth + 2).W))
  }

  private val s2_mergePercsum = Seq(
    s2_pathPercsum,
    s2_globalPercsum,
    s2_bwPercsum,
    s2_imliPercsum,
    s2_semCrcuPercsum,
    s2_semPpuPercsum
  )
  private val s2_sumPercsum = VecInit.tabulate(NumWays)(j => ParallelSingedExpandingAdd(s2_mergePercsum.map(_(j))))

  private val s2_mbtbResult        = io.mbtbResult
  private val s2_providerTakenMask = VecInit(io.providerTakenCtrs.map(_.bits.isPositive))
  private val s2_providerValid     = VecInit(io.providerTakenCtrs.map(_.valid))
  private val s2_providerCtr       = VecInit(io.providerTakenCtrs.map(_.bits))

  private val s2_hitMask = VecInit(s2_mbtbResult.map { mbtbResult =>
    mbtbResult.valid && mbtbResult.bits.attribute.isConditional
  })

  private val s2_wayIdx = s2_mbtbResult.map(mbtbResult => getWayIdx(mbtbResult.bits.cfiPosition))
  private val s2_biasIdxLowBits = VecInit(s2_providerTakenMask.zip(s2_providerValid).zip(s2_providerCtr).map {
    case ((taken, valid), ctr) => Cat(valid && ctr.isWeak, valid && taken)
  })
  private val s2_biasWayIdx = s2_wayIdx.zipWithIndex.map {
    case (wayIdx, i) =>
      val biasIdx = Cat(wayIdx, s2_biasIdxLowBits(i))
      biasIdx
  }

  private val s2_pathPred    = s2_wayIdx.map(wayIdx => s2_pathPercsum(wayIdx) >= 0.S)       // for performance counter
  private val s2_globalPred  = s2_wayIdx.map(wayIdx => s2_globalPercsum(wayIdx) >= 0.S)     // for performance counter
  private val s2_bwPred      = s2_wayIdx.map(wayIdx => s2_bwPercsum(wayIdx) >= 0.S)         // for performance counter
  private val s2_imliPred    = s2_wayIdx.map(wayIdx => s2_imliPercsum(wayIdx) >= 0.S)       // for performance counter
  private val s2_biasPred    = s2_biasWayIdx.map(biasIdx => s2_biasPercsum(biasIdx) >= 0.S) // for performance counter
  private val s2_semCrcuPred = s2_wayIdx.map(wayIdx => s2_semCrcuRawTaken(wayIdx))          // true raw CRCU sign for telemetry
  private val s2_semPpuPred  = s2_wayIdx.map(wayIdx => s2_semPpuPercsum(wayIdx) >= 0.S)     // for performance counter

  private val s2_totalPercsumAll = VecInit(s2_biasPercsum.zipWithIndex.map {
    case (biasPercsum, wayIdx) =>
      val idx = wayIdx >> BiasUseTageBitWidth
      biasPercsum +& s2_sumPercsum(idx)
  }.grouped(BiasTableNumWays / NumWays).toSeq.map(group => VecInit(group)))

  // Threshold comparisons are computed on post-H2P s2_totalPercsum below

  /*
   *  Phase 4fix20a: Pure-FF H2P-Only Local-History Statistical Corrector
   *  - 64 entries x 8 patterns (3-bit per-branch local outcome history) x 6-bit signed counter
   *  - Zero SRAM, zero backend wires, 3.0 GHz clean pure-FF lookup in S2
   *  - Allocates strictly on mispredicting conditional branches (H2P-only) to avoid aliasing
   */
  // Phase 6a: 128-entry Pure-FF Cost-Aware Load-Protected H2P Local-History SC (~1.0 KiB FF, 0 SRAM, 3.0 GHz clean)
  private val H2pEntries = 128
  private val H2pIdxBits = log2Ceil(H2pEntries)
  private val H2pTagBits = 12
  private val H2pHistLen = 3
  private def h2pIdxOf(startPc: UInt, cfiPos: UInt): UInt = {
    val p   = startPc(15, 2)
    val pos = cfiPos.pad(4)(3, 0)
    (p(6, 0) ^ p(13, 7) ^ Cat(0.U(3.W), pos))(H2pIdxBits - 1, 0)
  }
  private def h2pTagOf(startPc: UInt, cfiPos: UInt): UInt = {
    Cat(startPc(15, 8), cfiPos.pad(4)(3, 0))
  }
  private val h2pValid  = RegInit(VecInit.fill(H2pEntries)(false.B))
  private val h2pIsLoad = RegInit(VecInit.fill(H2pEntries)(false.B))
  private val h2pUseful = RegInit(VecInit.fill(H2pEntries)(0.U(2.W)))
  private val h2pTag    = RegInit(VecInit.fill(H2pEntries)(0.U(H2pTagBits.W)))
  private val h2pHist   = RegInit(VecInit.fill(H2pEntries)(0.U(H2pHistLen.W)))
  private val h2pCtr    = RegInit(VecInit.fill(H2pEntries)(VecInit.fill(1 << H2pHistLen)(0.S(6.W))))

  private val s2_h2pHit = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val s2_h2pContrib = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val s2_h2pPercsum = WireInit(VecInit.fill(NumBtbResultEntries)(0.S(7.W)))
  for (i <- 0 until NumBtbResultEntries) {
    val idx       = h2pIdxOf(s2_startPc.toUInt, s2_mbtbResult(i).bits.cfiPosition)
    val tag       = h2pTagOf(s2_startPc.toUInt, s2_mbtbResult(i).bits.cfiPosition)
    val hit       = SemEnable.B && s2_hitMask(i) && h2pValid(idx) && (h2pTag(idx) === tag)
    val ctr       = h2pCtr(idx)(h2pHist(idx))
    val isLoadDep = s2_semLoadDepMask(s2_wayIdx(i)) || h2pIsLoad(idx)
    val strong    = Mux(isLoadDep, (ctr >= 5.S) || (ctr <= -5.S), (ctr >= 6.S) || (ctr <= -6.S))
    s2_h2pHit(i)     := hit
    s2_h2pContrib(i) := hit && strong
    s2_h2pPercsum(i) := Mux(hit && strong, Cat(ctr, 0.U(1.W)).asSInt, 0.S(7.W))
  }

  private val s2_totalPercsumBase = VecInit(s2_wayIdx.zip(s2_biasIdxLowBits).map { case (wayIdx, lowBits) =>
    s2_totalPercsumAll(wayIdx)(lowBits)
  })
  private val s2_totalPercsum = VecInit.tabulate(NumBtbResultEntries) { i =>
    s2_totalPercsumBase(i) +& s2_h2pPercsum(i)
  }
  private val s2_noSpePred = VecInit(s2_totalPercsumBase.zip(s2_wayIdx).map { case (tot, wayIdx) =>
    (tot -& (s2_semCrcuPercsum(wayIdx) +& s2_semPpuPercsum(wayIdx))) >= 0.S
  })

  private val s2_sumAboveThresholdShift1 = VecInit.tabulate(NumBtbResultEntries) { i =>
    aboveThreshold(s2_totalPercsum(i), scThreshold(s2_wayIdx(i)).value >> 4)
  }
  private val s2_sumAboveThresholdShift2 = VecInit.tabulate(NumBtbResultEntries) { i =>
    aboveThreshold(s2_totalPercsum(i), scThreshold(s2_wayIdx(i)).value >> 5)
  }
  private val s2_sumAboveThresholdShift3 = VecInit.tabulate(NumBtbResultEntries) { i =>
    aboveThreshold(s2_totalPercsum(i), scThreshold(s2_wayIdx(i)).value >> 6)
  }
  XSPerfAccumulate("sc_h2p_pred_hit", s2_fire && s2_h2pHit.reduce(_ || _))
  XSPerfAccumulate("sc_h2p_pred_contrib", s2_fire && s2_h2pContrib.reduce(_ || _))

  require(
    NumBtbResultEntries == s2_mbtbResult.length,
    s"NumBtbResultEntries $NumBtbResultEntries != s2_mbtbResult.length ${s2_mbtbResult.length}"
  )

  private val s2_scPred        = VecInit(s2_totalPercsum.map(_ >= 0.S))
  private val s2_thresholds    = VecInit(scThreshold.map(_.value >> 3))
  private val s2_useScPred     = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val s2_sumAboveThres = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))

  for (i <- 0 until NumBtbResultEntries) {
    val predValid    = s2_hitMask(i) && s2_providerValid(i)
    val sum          = s2_totalPercsum(i)
    val thres        = s2_thresholds(s2_wayIdx(i))
    val tageConfHigh = s2_providerCtr(i).isSaturatePositive || s2_providerCtr(i).isSaturateNegative
    val tageConfMid  = s2_providerCtr(i).isMid
    val tageConfLow  = s2_providerCtr(i).isWeak

    val conf = MuxCase(
      false.B,
      Seq(
        (predValid && tageConfHigh) -> s2_sumAboveThresholdShift1(i),
        (predValid && tageConfMid)  -> s2_sumAboveThresholdShift2(i),
        (predValid && tageConfLow)  -> s2_sumAboveThresholdShift3(i)
      )
    )
    s2_useScPred(i)     := conf && io.enable
    s2_sumAboveThres(i) := Mux(predValid, conf, true.B)
    dontTouch(tageConfHigh)
    dontTouch(tageConfMid)
    dontTouch(tageConfLow)
    dontTouch(conf)
  }

  io.scTakenMask := s2_scPred
  io.scUsed      := s2_useScPred

  s2_useScPred.zip(s2_providerValid).foreach { case (use, valid) =>
    XSError(s2_fire && use && !valid, "SC useScPred is true but tage provider is invalid!\n")
  }

  io.meta.scBiasLowerBits := RegEnable(s2_biasIdxLowBits, s2_fire)

  io.meta.scPred         := RegEnable(s2_scPred, s2_fire)
  io.meta.tagePred       := RegEnable(s2_providerTakenMask, s2_fire)
  io.meta.tageCtr        := RegEnable(VecInit(s2_providerCtr.map(_.value)), s2_fire)
  io.meta.tagePredValid  := RegEnable(s2_providerValid, s2_fire)
  io.meta.useScPred      := RegEnable(s2_useScPred, s2_fire)
  io.meta.sumAboveThres  := RegEnable(s2_sumAboveThres, s2_fire)
  io.meta.semCrcuValid   := RegEnable(s2_semCrcuValid, false.B, s2_fire)
  io.meta.semCrcuIdx     := RegEnable(s2_semCrcuIdx, s2_fire)
  io.meta.semPpuIdx      := RegEnable(s2_semPpuIdx, s2_fire)
  io.meta.semBrOpHitMask := RegEnable(s2_semBrOpHitMask, 0.U(NumWays.W), s2_fire)
  io.meta.semLoadDepMask := RegEnable(s2_semLoadDepMask, 0.U(NumWays.W), s2_fire)

  io.meta.debug_scPathTakenVec.get    := VecInit(s2_pathPred.map(RegEnable(_, s2_fire))) // for performance counter
  io.meta.debug_scGlobalTakenVec.get  := VecInit(s2_globalPred.map(RegEnable(_, s2_fire)))
  io.meta.debug_scBWTakenVec.get      := VecInit(s2_bwPred.map(RegEnable(_, s2_fire)))
  io.meta.debug_scImliTakenVec.get    := VecInit(s2_imliPred.map(RegEnable(_, s2_fire)))
  io.meta.debug_scBiasTakenVec.get    := VecInit(s2_biasPred.map(RegEnable(_, s2_fire)))
  io.meta.debug_scSemCrcuTakenVec.get := VecInit(s2_semCrcuPred.map(RegEnable(_, s2_fire)))
  io.meta.debug_scSemPpuTakenVec.get  := VecInit(s2_semPpuPred.map(RegEnable(_, s2_fire)))
  io.meta.debug_scNoSpeTakenVec.get   := VecInit(s2_noSpePred.map(RegEnable(_, s2_fire)))

  io.meta.debug_predPathIdx.get   := RegEnable(MixedVecInit(s2_pathIdx), s2_fire) // for debug
  io.meta.debug_predGlobalIdx.get := RegEnable(MixedVecInit(s2_globalIdx), s2_fire)
  io.meta.debug_predBWIdx.get     := RegEnable(MixedVecInit(s2_bwIdx), s2_fire)
  io.meta.debug_predImliIdx.get   := RegEnable(s2_imliIdx, s2_fire)
  io.meta.debug_predBiasIdx.get   := RegEnable(s2_biasIdx, s2_fire)

  /*
   *  train pipeline stage 0
   */
  private val t0_fire     = io.stageCtrl.t0_fire && io.enable
  private val t0_meta     = io.train.meta.sc
  private val t0_commonHR = io.train.meta.commonHR
  private val t0_bankMask = getBankMask(io.train.startPc)
  private val t0_pathIdx = PathTableInfos.zip(pathTable).map { case (info, table) =>
    table.getPathTableIdx(
      io.train.startPc,
      new FoldedHistoryInfo(info.HistoryLength, min(info.HistoryLength, log2Ceil(info.NumSets))),
      io.trainFoldedPathHist
    )
  }
  private val t0_globalIdx = GlobalTableInfos.zip(globalTable).map { case (info, table) =>
    table.getTableIdx(io.train.startPc, t0_commonHR.ghr(info.HistoryLength - 1, 0))
  }
  private val t0_bwIdx = BackwardTableInfos.zip(bwTable).map { case (info, table) =>
    table.getTableIdx(io.train.startPc, t0_commonHR.bw(info.HistoryLength - 1, 0))
  }
  private val t0_imliIdx     = imliTable.getTableIdx(io.train.startPc, t0_commonHR.imli)
  private val t0_biasIdx     = biasTable.getBiasTableIdx(io.train.startPc)
  private val t0_branches    = io.train.branches
  private val t0_mbtbEntries = io.train.meta.mbtb.entries.flatten
  // if the branch cfi not in mbtbResult, do not train
  // During training, find the predicted scPred and lowBits values in the order of the predicted mbtbResult
  // MBTB may invalidate entry with larger idx during multihit, and the order needs to be reversed
  private val t0_branchesScIdxHitVec = WireInit(VecInit.fill(ResolveEntryBranchNumber)(false.B))
  private val t0_branchesScIdxVec =
    WireInit(VecInit.fill(ResolveEntryBranchNumber)(0.U(log2Ceil(NumBtbResultEntries).W)))
  t0_branches.zipWithIndex.foreach { case (branch, branchIdx) =>
    for (i <- (0 until NumBtbResultEntries).reverse) {
      when(branch.valid && t0_mbtbEntries(i).hit(branch.bits)) {
        t0_branchesScIdxHitVec(branchIdx) := true.B
        t0_branchesScIdxVec(branchIdx)    := i.U
      }
    }
  }
  private val t0_writeTakenVec =
    VecInit(t0_branches.map(b => b.valid && b.bits.taken && b.bits.attribute.isConditional))
  private val t0_writeValidVec =
    VecInit(t0_branches.zip(t0_branchesScIdxHitVec).zip(t0_branchesScIdxVec).zip(t0_writeTakenVec).map {
      case (((b, hit), predIdx), taken) =>
        b.valid && b.bits.attribute.isConditional && hit && t0_meta.tagePredValid(predIdx) &&
        (!(t0_meta.useScPred(predIdx) && t0_meta.scPred(predIdx) === taken) || !(t0_meta.useScPred(predIdx) &&
          t0_meta.tagePredValid(predIdx) && t0_meta.scPred(predIdx) === t0_meta.tagePred(predIdx)))
    })
  private val t0_needWrite    = t0_writeValidVec.reduce(_ || _)
  private val t0_bankConflict = t0_needWrite && s0_fire && t0_bankMask === s0_bankMask
  io.trainReady := !t0_bankConflict
  pathTable.zip(t0_pathIdx).foreach { case (table, idx) =>
    table.io.trainReadReq.valid         := t0_fire && t0_needWrite && PathEnable.B
    table.io.trainReadReq.bits.setIdx   := idx
    table.io.trainReadReq.bits.bankMask := t0_bankMask
  }
  globalTable.zip(t0_globalIdx).foreach { case (table, idx) =>
    table.io.trainReadReq.valid         := t0_fire && t0_needWrite && t0_commonHR.valid && GlobalEnable.B
    table.io.trainReadReq.bits.setIdx   := idx
    table.io.trainReadReq.bits.bankMask := t0_bankMask
  }
  bwTable.zip(t0_bwIdx).foreach { case (table, idx) =>
    table.io.trainReadReq.valid         := t0_fire && t0_needWrite && t0_commonHR.valid && BWEnable.B
    table.io.trainReadReq.bits.setIdx   := idx
    table.io.trainReadReq.bits.bankMask := t0_bankMask
  }
  imliTable.io.trainReadReq.valid         := t0_fire && t0_needWrite && ImliEnable.B
  imliTable.io.trainReadReq.bits.setIdx   := t0_imliIdx
  imliTable.io.trainReadReq.bits.bankMask := t0_bankMask

  biasTable.io.trainReadReq.valid         := t0_fire && t0_needWrite && BiasEnable.B
  biasTable.io.trainReadReq.bits.setIdx   := t0_biasIdx
  biasTable.io.trainReadReq.bits.bankMask := t0_bankMask

  private val t0_semCrcuValid   = t0_meta.semCrcuValid && SemEnable.B
  private val t0_semCrcuIdx     = t0_meta.semCrcuIdx
  private val t0_semPpuIdx      = t0_meta.semPpuIdx
  private val t0_semBrOpHitMask = t0_meta.semBrOpHitMask
  private val t0_semPpuValid    = t0_semBrOpHitMask.orR && SemEnable.B

  semCrcuTable.io.trainReadReq.valid         := t0_fire && t0_needWrite && t0_semCrcuValid
  semCrcuTable.io.trainReadReq.bits.setIdx   := t0_semCrcuIdx
  semCrcuTable.io.trainReadReq.bits.bankMask := t0_bankMask

  semPpuTrainSram.zipWithIndex.foreach { case (bank, bankIdx) =>
    bank.io.r.req.valid       := t0_fire && t0_needWrite && t0_semPpuValid && t0_bankMask(bankIdx)
    bank.io.r.req.bits.setIdx := t0_semPpuIdx
  }

  dontTouch(t0_bankConflict)
  XSPerfAccumulate("t0_writeConflict", t0_bankConflict)

  // Forward-declared T2->T1 bypass wires for semPpuTrainSram same-bank/same-set RAW hazard
  private val t2_semPpuFwdValid    = Wire(Bool())
  private val t2_semPpuFwdBankMask = Wire(UInt(NumBanks.W))
  private val t2_semPpuFwdSetIdx   = Wire(UInt(log2Ceil(SemPpuTableInfo.NumSets).W))
  private val t2_semPpuFwdWayMask  = Wire(Vec(NumWays, Bool()))
  private val t2_semPpuFwdEntries  = Wire(Vec(NumWays, new ScEntry()))

  /*
   *  train pipeline stage 1
   */
  private val t1_fire     = RegNext(t0_fire, false.B)
  private val t1_branches = RegEnable(io.train.branches, t0_fire)
  private val t1_meta     = RegEnable(t0_meta, 0.U.asTypeOf(t0_meta), t0_fire)
  private val t1_commonHR = RegEnable(t0_commonHR, t0_fire)
  private val t1_startPc  = RegEnable(io.train.startPc, t0_fire)

  private val t1_bankMask     = RegEnable(t0_bankMask, t0_fire)
  private val t1_pathSetIdx   = RegEnable(VecInit(t0_pathIdx), t0_fire)
  private val t1_globalSetIdx = RegEnable(VecInit(t0_globalIdx), t0_fire)

  private val t1_bwSetIdx       = RegEnable(VecInit(t0_bwIdx), t0_fire)
  private val t1_imliSetIdx     = RegEnable(t0_imliIdx, t0_fire)
  private val t1_biasSetIdx     = RegEnable(t0_biasIdx, t0_fire)
  private val t1_semCrcuValid   = RegEnable(t0_semCrcuValid, false.B, t0_fire)
  private val t1_semCrcuSetIdx  = RegEnable(t0_semCrcuIdx, t0_fire)
  private val t1_semPpuValid    = RegEnable(t0_semPpuValid, false.B, t0_fire)
  private val t1_semPpuSetIdx   = RegEnable(t0_semPpuIdx, t0_fire)
  private val t1_semBrOpHitMask = RegEnable(t0_semBrOpHitMask, 0.U(NumWays.W), t0_fire)

  private val t1_oldPathEntries = Mux(
    PathEnable.B,
    VecInit(pathTable.map(_.io.trainReadResp)),
    VecInit.fill(NumPathTables)(VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry())))
  )
  private val t1_oldGlobalEntries = Mux(
    t1_commonHR.valid && GlobalEnable.B,
    VecInit(globalTable.map(_.io.trainReadResp)),
    VecInit.fill(NumGlobalTables)(VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry())))
  )
  private val t1_oldBWEntries = Mux(
    t1_commonHR.valid && BWEnable.B,
    VecInit(bwTable.map(_.io.trainReadResp)),
    VecInit.fill(NumBWTables)(VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry())))
  )
  private val t1_oldImliEntries = Mux(
    ImliEnable.B,
    imliTable.io.trainReadResp,
    VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry()))
  )
  private val t1_oldBiasEntries = Mux(
    BiasEnable.B,
    biasTable.io.trainReadResp,
    VecInit.fill(BiasTableNumWays)(0.U.asTypeOf(new ScEntry()))
  )
  private val t1_oldSemCrcuEntries = Mux(
    t1_semCrcuValid,
    semCrcuTable.io.trainReadResp,
    VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry()))
  )
  private val t1_semPpuRawEntries = Mux1H(t1_bankMask, semPpuTrainSram.map(_.io.r.resp.data))
  private val t1_semPpuFwdHit = t2_semPpuFwdValid &&
    (t2_semPpuFwdBankMask === t1_bankMask) &&
    (t2_semPpuFwdSetIdx === t1_semPpuSetIdx)
  private val t1_oldSemPpuEntries = VecInit.tabulate(NumWays) { w =>
    Mux(
      t1_semPpuValid,
      Mux(t1_semPpuFwdHit && t2_semPpuFwdWayMask(w), t2_semPpuFwdEntries(w), t1_semPpuRawEntries(w)),
      0.U.asTypeOf(new ScEntry())
    )
  }
  private val t1_oldBiasLowBits = RegEnable(t0_meta.scBiasLowerBits, t0_fire)

  private val t1_branchesWayIdxVec   = VecInit(t1_branches.map(b => getWayIdx(b.bits.cfiPosition)))
  private val t1_branchesScIdxHitVec = RegEnable(t0_branchesScIdxHitVec, t0_fire)
  private val t1_branchesScIdxVec    = RegEnable(t0_branchesScIdxVec, t0_fire)

  private val t1_writeTakenVec    = RegEnable(t0_writeTakenVec, t0_fire)
  private val t1_writeValidVecReg = RegEnable(t0_writeValidVec, t0_fire)
  private val t1_writeValidVec    = VecInit(t1_writeValidVecReg.map(_ && t1_fire))
  private val t1_writeValid       = t1_writeValidVec.reduce(_ || _)

  // Phase 6a: Train 128-entry Cost-Aware Load-Protected H2P local-history corrector in T1
  private val t1_h2pHitAny       = WireInit(false.B)
  private val t1_h2pAllocAny     = WireInit(false.B)
  private val t1_h2pLoadProtAny  = WireInit(false.B)
  when(SemEnable.B && t1_fire) {
    for (i <- 0 until ResolveEntryBranchNumber) {
      val predIdx  = t1_branchesScIdxVec(i)
      val brWayIdx = t1_branchesWayIdxVec(i)
      val brIsLoad = t1_meta.semLoadDepMask(brWayIdx)
      val valid    = t1_writeValidVec(i)
      val taken    = t1_writeTakenVec(i)
      val mispred  = (t1_meta.tagePred(predIdx) =/= taken) || (t1_meta.scPred(predIdx) =/= taken)
      val idx      = h2pIdxOf(t1_startPc.toUInt, t1_branches(i).bits.cfiPosition)
      val tag      = h2pTagOf(t1_startPc.toUInt, t1_branches(i).bits.cfiPosition)
      val hit      = h2pValid(idx) && (h2pTag(idx) === tag)
      val hist     = h2pHist(idx)
      val oldCtr   = h2pCtr(idx)(hist)
      val nextCtr  = Mux(
        taken,
        Mux(oldCtr === 31.S(6.W), 31.S(6.W), oldCtr + 1.S(6.W)),
        Mux(oldCtr === -32.S(6.W), -32.S(6.W), oldCtr - 1.S(6.W))
      )
      when(valid && hit) {
        t1_h2pHitAny      := true.B
        h2pCtr(idx)(hist) := nextCtr
        h2pHist(idx)      := Cat(hist(H2pHistLen - 2, 0), taken)
        h2pIsLoad(idx)    := h2pIsLoad(idx) || brIsLoad
        h2pUseful(idx)    := Mux(h2pUseful(idx) === 3.U, 3.U, h2pUseful(idx) + 1.U)
      }.elsewhen(valid && mispred) {
        val protectedLoad = h2pValid(idx) && h2pIsLoad(idx) && !brIsLoad && (h2pUseful(idx) =/= 0.U)
        when(protectedLoad) {
          t1_h2pLoadProtAny := true.B
          h2pUseful(idx)    := h2pUseful(idx) - 1.U
        }.otherwise {
          t1_h2pAllocAny := true.B
          h2pValid(idx)  := true.B
          h2pIsLoad(idx) := brIsLoad
          h2pUseful(idx) := Mux(brIsLoad, 2.U, 0.U)
          h2pTag(idx)    := tag
          h2pHist(idx)   := Cat(0.U((H2pHistLen - 1).W), taken)
          for (p <- 0 until (1 << H2pHistLen)) {
            h2pCtr(idx)(p) := 0.S(6.W)
          }
        }
      }
    }
  }
  XSPerfAccumulate("sc_h2p_train_hit", t1_h2pHitAny)
  XSPerfAccumulate("sc_h2p_train_alloc", t1_h2pAllocAny)
  XSPerfAccumulate("sc_h2p_load_protected", t1_h2pLoadProtAny)

  require(
    t1_branchesWayIdxVec(0).getWidth == log2Ceil(NumWays),
    s"t1_branchesWayIdxVec entry width: ${t1_branchesWayIdxVec(0).getWidth} " +
      s"should be the same as log2Ceil(NumWays): ${log2Ceil(NumWays)}"
  )

  /************ get new threshold************/
  private val t1_thresholdOverflowVec  = WireInit(VecInit.fill(NumWays)(false.B))
  private val t1_thresholdUnderflowVec = WireInit(VecInit.fill(NumWays)(false.B))
  private val t1_writeThresVec         = VecInit.tabulate(NumWays)(_ => ThresholdCounter.Init)

  // For each reslove branch, record its update direction, whether it has been updated, and which way it has been updated to
  private val thresholdWayMask =
    VecInit(Seq.fill(ResolveEntryBranchNumber)(VecInit(Seq.fill(NumWays)(false.B))))
  private val thresholdDirMask =
    VecInit(Seq.fill(ResolveEntryBranchNumber)(VecInit(Seq.fill(NumWays)(false.B))))
  t1_writeValidVec.zip(t1_writeTakenVec).zip(t1_branchesWayIdxVec).zip(t1_branchesScIdxVec).zipWithIndex.foreach {
    case ((((valid, taken), writeIdx), oldIdx), i) =>
      val scWrong = taken =/= t1_meta.scPred(oldIdx)
      val needUpdate = valid && t1_meta.tagePredValid(oldIdx) &&
        (scWrong || !t1_meta.sumAboveThres(oldIdx))
      thresholdWayMask(i)(writeIdx) := needUpdate
      thresholdDirMask(i)(writeIdx) := scWrong
  }
  scThreshold.zip(t1_writeThresVec).zipWithIndex.foreach { case ((oldEntry, newEntry), i) =>
    val writeHit = thresholdWayMask.map(_(i))
    val writeDir = thresholdDirMask.map(_(i))
    val inc      = PopCount(writeHit.zip(writeDir).map { case (hit, dir) => hit && dir })
    val dec      = PopCount(writeHit.zip(writeDir).map { case (hit, dir) => hit && !dir })
    val updated  = Mux(inc >= dec, oldEntry.getIncrease(inc - dec), oldEntry.getDecrease(dec - inc))
    t1_thresholdOverflowVec(i)  := updated.value > MaxThreshold.U
    t1_thresholdUnderflowVec(i) := updated.value < MinThreshold.U
    newEntry := Mux(
      updated.value >= MinThreshold.U && updated.value <= MaxThreshold.U,
      updated,
      scThreshold(i)
    )
  }
  dontTouch(t1_writeThresVec)

  // calculate new path table entries
  private val t1_writePathEntryVec = WireInit(
    VecInit.fill(NumPathTables)(VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry())))
  )
  t1_oldPathEntries.zip(t1_writePathEntryVec).foreach {
    case (oldEntries: Vec[ScEntry], writeEntries: Vec[ScEntry]) =>
      writeEntries := updateEntry(
        oldEntries,
        t1_writeValidVec,
        t1_writeTakenVec,
        t1_branchesWayIdxVec,
        t1_branchesScIdxVec,
        t1_meta
      )
  }
  dontTouch(t1_writePathEntryVec)

  // calculate new global table entries
  private val t1_writeGlobalEntryVec = WireInit(
    VecInit.fill(NumGlobalTables)(VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry())))
  )
  t1_oldGlobalEntries.zip(t1_writeGlobalEntryVec).foreach {
    case (oldEntries: Vec[ScEntry], writeEntries: Vec[ScEntry]) =>
      writeEntries := updateEntry(
        oldEntries,
        t1_writeValidVec,
        t1_writeTakenVec,
        t1_branchesWayIdxVec,
        t1_branchesScIdxVec,
        t1_meta
      )
  }

  private val t1_writeBWEntryVec = WireInit(
    VecInit.fill(NumBWTables)(VecInit.fill(NumWays)(0.U.asTypeOf(new ScEntry())))
  )
  t1_oldBWEntries.zip(t1_writeBWEntryVec).foreach {
    case (oldEntries: Vec[ScEntry], writeEntries: Vec[ScEntry]) =>
      writeEntries := updateEntry(
        oldEntries,
        t1_writeValidVec,
        t1_writeTakenVec,
        t1_branchesWayIdxVec,
        t1_branchesScIdxVec,
        t1_meta
      )
  }

  private val t1_writeImliEntryVec = updateEntry(
    t1_oldImliEntries,
    t1_writeValidVec,
    t1_writeTakenVec,
    t1_branchesWayIdxVec,
    t1_branchesScIdxVec,
    t1_meta
  )

  private val t1_writeSemCrcuEntryVec = updateEntry(
    t1_oldSemCrcuEntries,
    t1_writeValidVec,
    t1_writeTakenVec,
    t1_branchesWayIdxVec,
    t1_branchesScIdxVec,
    t1_meta
  )

  private val t1_writeSemPpuEntryVec = updateEntry(
    t1_oldSemPpuEntries,
    t1_writeValidVec,
    t1_writeTakenVec,
    t1_branchesWayIdxVec,
    t1_branchesScIdxVec,
    t1_meta
  )

  // calculate bias table new entries and wayMask
  private val t1_writeBiasEntryVec = WireInit(VecInit.fill(BiasTableNumWays)(0.U.asTypeOf(new ScEntry())))

  // For each reslove branch, record its update direction, whether it has been updated, and which way it has been updated to
  private val writeBiasWayMask =
    VecInit(Seq.fill(t1_writeValidVec.length)(VecInit(Seq.fill(t1_oldBiasEntries.length)(false.B))))
  private val writeBiasDirMask =
    VecInit(Seq.fill(t1_writeValidVec.length)(VecInit(Seq.fill(t1_oldBiasEntries.length)(false.B))))
  t1_writeValidVec.zip(t1_writeTakenVec).zip(t1_branchesWayIdxVec).zip(t1_branchesScIdxVec).zipWithIndex.foreach {
    case ((((valid, taken), writeIdx), oldIdx), i) =>
      val biasWayIdx = Cat(writeIdx, t1_oldBiasLowBits(oldIdx))
      val needUpdate = valid && t1_meta.tagePredValid(oldIdx) &&
        (t1_meta.scPred(oldIdx) =/= taken || !t1_meta.sumAboveThres(oldIdx))
      writeBiasWayMask(i)(biasWayIdx) := needUpdate
      writeBiasDirMask(i)(biasWayIdx) := taken
  }
  t1_oldBiasEntries.zip(t1_writeBiasEntryVec).zipWithIndex.foreach { case ((oldEntry, newEntry), i) =>
    val writeHit = writeBiasWayMask.map(_(i))
    val writeDir = writeBiasDirMask.map(_(i))
    val inc      = PopCount(writeHit.zip(writeDir).map { case (hit, dir) => hit && dir })
    val dec      = PopCount(writeHit.zip(writeDir).map { case (hit, dir) => hit && !dir })

    newEntry.ctr := Mux(inc >= dec, oldEntry.ctr.getIncrease(inc - dec), oldEntry.ctr.getDecrease(dec - inc))
  }
  dontTouch(t1_startPc)
  dontTouch(t1_branchesScIdxHitVec)
  dontTouch(writeBiasWayMask)
  dontTouch(writeBiasDirMask)
  dontTouch(t1_writeBiasEntryVec)

  when(t1_writeValid) {
    scThreshold := t1_writeThresVec
  }

  /*
   *  train pipeline stage 2
   */
  private val t2_writeValid           = RegNext(t1_writeValid, false.B)
  private val t2_bankMask             = RegEnable(t1_bankMask, t1_fire)
  private val t2_pathSetIdx           = RegEnable(t1_pathSetIdx, t1_fire)
  private val t2_globalSetIdx         = RegEnable(t1_globalSetIdx, t1_fire)
  private val t2_bwSetIdx             = RegEnable(t1_bwSetIdx, t1_fire)
  private val t2_imliSetIdx           = RegEnable(t1_imliSetIdx, t1_fire)
  private val t2_biasSetIdx           = RegEnable(t1_biasSetIdx, t1_fire)
  private val t2_semCrcuValid         = RegEnable(t1_semCrcuValid, false.B, t1_fire)
  private val t2_semCrcuSetIdx        = RegEnable(t1_semCrcuSetIdx, t1_fire)
  private val t2_semPpuValid          = RegEnable(t1_semPpuValid, false.B, t1_fire)
  private val t2_semPpuSetIdx         = RegEnable(t1_semPpuSetIdx, t1_fire)
  private val t2_semBrOpHitMask       = RegEnable(t1_semBrOpHitMask, 0.U(NumWays.W), t1_fire)
  private val t2_commonHR             = RegEnable(t1_commonHR, t1_fire)
  private val t2_oldPathEntries       = RegEnable(t1_oldPathEntries, t1_fire)
  private val t2_oldGlobalEntries     = RegEnable(t1_oldGlobalEntries, t1_fire)
  private val t2_oldBWEntries         = RegEnable(t1_oldBWEntries, t1_fire)
  private val t2_oldImliEntries       = RegEnable(t1_oldImliEntries, t1_fire)
  private val t2_oldBiasEntries       = RegEnable(t1_oldBiasEntries, t1_fire)
  private val t2_oldSemCrcuEntries    = RegEnable(t1_oldSemCrcuEntries, t1_fire)
  private val t2_oldSemPpuEntries     = RegEnable(t1_oldSemPpuEntries, t1_fire)
  private val t2_writePathEntryVec    = RegEnable(t1_writePathEntryVec, t1_fire)
  private val t2_writeGlobalEntryVec  = RegEnable(t1_writeGlobalEntryVec, t1_fire)
  private val t2_writeBWEntryVec      = RegEnable(t1_writeBWEntryVec, t1_fire)
  private val t2_writeBiasEntryVec    = RegEnable(t1_writeBiasEntryVec, t1_fire)
  private val t2_writeImliEntryVec    = RegEnable(t1_writeImliEntryVec, t1_fire)
  private val t2_writeSemCrcuEntryVec = RegEnable(t1_writeSemCrcuEntryVec, t1_fire)
  private val t2_writeSemPpuEntryVec  = RegEnable(t1_writeSemPpuEntryVec, t1_fire)
  private val t2_writePathWayMaskVec =
    t2_oldPathEntries.zip(t2_writePathEntryVec).map { case (oldEntries, newEntries) =>
      updateWayMask(oldEntries, newEntries)
    }
  private val t2_writeGlobalEntryWayMaskVec =
    t2_oldGlobalEntries.zip(t2_writeGlobalEntryVec).map { case (oldEntries, newEntries) =>
      updateWayMask(oldEntries, newEntries)
    }
  private val t2_writeBWEntryWayMaskVec =
    t2_oldBWEntries.zip(t2_writeBWEntryVec).map { case (oldEntries, newEntries) =>
      updateWayMask(oldEntries, newEntries)
    }
  private val t2_writeBiasWayMask = WireInit(VecInit.fill(BiasTableNumWays)(false.B))
  t2_oldBiasEntries.zip(t2_writeBiasEntryVec).zip(t2_writeBiasWayMask).foreach {
    case ((oldEntry, newEntry), wayMask) =>
      when(oldEntry.ctr =/= newEntry.ctr) {
        wayMask := true.B
      }
  }
  private val t2_writeImliWayMask    = updateWayMask(t2_oldImliEntries, t2_writeImliEntryVec)
  private val t2_writeSemCrcuWayMask = updateWayMask(t2_oldSemCrcuEntries, t2_writeSemCrcuEntryVec)
  private val t2_writeSemPpuWayMask = VecInit(
    updateWayMask(t2_oldSemPpuEntries, t2_writeSemPpuEntryVec).zipWithIndex.map { case (m, w) =>
      m && t2_semBrOpHitMask(w)
    }
  )

  // Connect T2->T1 bypass for semPpuTrainSram
  t2_semPpuFwdValid    := t2_writeValid && t2_semPpuValid
  t2_semPpuFwdBankMask := t2_bankMask
  t2_semPpuFwdSetIdx   := t2_semPpuSetIdx
  t2_semPpuFwdWayMask  := t2_writeSemPpuWayMask
  t2_semPpuFwdEntries  := t2_writeSemPpuEntryVec

  // new entries write back to tables
  pathTable.zip(t2_pathSetIdx).zip(t2_writePathEntryVec).zip(t2_writePathWayMaskVec).foreach {
    case (((table, idx), writeEntries), writeWayMask) =>
      table.io.update.valid    := t2_writeValid && PathEnable.B
      table.io.update.setIdx   := idx
      table.io.update.bankMask := t2_bankMask
      table.io.update.wayMask  := writeWayMask
      table.io.update.entryVec := writeEntries
  }

  globalTable.zip(t2_globalSetIdx).zip(t2_writeGlobalEntryVec).zip(t2_writeGlobalEntryWayMaskVec).foreach {
    case (((table, idx), writeEntries), writeWayMask) =>
      table.io.update.valid    := t2_writeValid && t2_commonHR.valid && GlobalEnable.B
      table.io.update.setIdx   := idx
      table.io.update.bankMask := t2_bankMask
      table.io.update.wayMask  := writeWayMask
      table.io.update.entryVec := writeEntries
  }

  bwTable.zip(t2_bwSetIdx).zip(t2_writeBWEntryVec).zip(t2_writeBWEntryWayMaskVec).foreach {
    case (((table, idx), writeEntries), writeWayMask) =>
      table.io.update.valid    := t2_writeValid && t2_commonHR.valid && BWEnable.B
      table.io.update.setIdx   := idx
      table.io.update.bankMask := t2_bankMask
      table.io.update.wayMask  := writeWayMask
      table.io.update.entryVec := writeEntries
  }

  imliTable.io.update.valid    := t2_writeValid && ImliEnable.B
  imliTable.io.update.setIdx   := t2_imliSetIdx
  imliTable.io.update.bankMask := t2_bankMask
  imliTable.io.update.wayMask  := t2_writeImliWayMask
  imliTable.io.update.entryVec := t2_writeImliEntryVec

  biasTable.io.update.valid    := t2_writeValid && BiasEnable.B
  biasTable.io.update.setIdx   := t2_biasSetIdx
  biasTable.io.update.bankMask := t2_bankMask
  biasTable.io.update.wayMask  := t2_writeBiasWayMask
  biasTable.io.update.entryVec := t2_writeBiasEntryVec

  semCrcuTable.io.update.valid    := t2_writeValid && t2_semCrcuValid
  semCrcuTable.io.update.setIdx   := t2_semCrcuSetIdx
  semCrcuTable.io.update.bankMask := t2_bankMask
  semCrcuTable.io.update.wayMask  := t2_writeSemCrcuWayMask
  semCrcuTable.io.update.entryVec := t2_writeSemCrcuEntryVec

  semPpuPredSram.zipWithIndex.foreach { case (bank, bankIdx) =>
    val wValid = t2_writeValid && t2_semPpuValid && t2_bankMask(bankIdx) && t2_writeSemPpuWayMask.asUInt.orR
    bank.io.w.req.valid            := wValid
    bank.io.w.req.bits.setIdx      := t2_semPpuSetIdx
    bank.io.w.req.bits.waymask.get := t2_writeSemPpuWayMask.asUInt
    bank.io.w.req.bits.data        := t2_writeSemPpuEntryVec
  }
  semPpuTrainSram.zipWithIndex.foreach { case (bank, bankIdx) =>
    val wValid = t2_writeValid && t2_semPpuValid && t2_bankMask(bankIdx) && t2_writeSemPpuWayMask.asUInt.orR
    bank.io.w.req.valid            := wValid
    bank.io.w.req.bits.setIdx      := t2_semPpuSetIdx
    bank.io.w.req.bits.waymask.get := t2_writeSemPpuWayMask.asUInt
    bank.io.w.req.bits.data        := t2_writeSemPpuEntryVec
  }

  /*
   *  PerfAccumulate
   */

  private val scCorrectVec   = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scWrongVec     = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val tageCorrectVec = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val tageWrongVec   = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val trainUseScVec  = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))

  private val scPathCorrectVec   = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scPathWrongVec     = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scGlobalCorrectVec = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scGlobalWrongVec   = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scBWCorrectVec     = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scBWWrongVec       = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scImliCorrectVec    = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scImliWrongVec      = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scBiasCorrectVec    = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scBiasWrongVec      = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scSemCrcuCorrectVec = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scSemCrcuWrongVec   = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scSemPpuCorrectVec  = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scSemPpuWrongVec    = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val speFlipScCorrectVec = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val speFlipScWrongVec   = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))

  private val scUsedVec    = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val scNotUsedVec = WireInit(VecInit.fill(NumBtbResultEntries)(false.B))
  private val changeVec    = VecInit.fill(NumWays)(false.B)
  // foreach train branches
  for (i <- 0 until ResolveEntryBranchNumber) {
    val branchWayIdx = t1_branchesScIdxVec(i)
    when(t1_meta.useScPred(branchWayIdx) && t1_writeValidVec(i)) {
      tageCorrectVec(branchWayIdx) := t1_writeTakenVec(i) === t1_meta.tagePred(branchWayIdx)
      tageWrongVec(branchWayIdx)   := t1_writeTakenVec(i) =/= t1_meta.tagePred(branchWayIdx)
      scCorrectVec(branchWayIdx)   := t1_writeTakenVec(i) === t1_meta.scPred(branchWayIdx)
      scWrongVec(branchWayIdx)     := t1_writeTakenVec(i) =/= t1_meta.scPred(branchWayIdx)
      trainUseScVec(branchWayIdx)  := true.B

      scPathCorrectVec(branchWayIdx) := t1_writeTakenVec(i) === t1_meta.debug_scPathTakenVec.get(branchWayIdx)
      scPathWrongVec(branchWayIdx)   := t1_writeTakenVec(i) =/= t1_meta.debug_scPathTakenVec.get(branchWayIdx)
      scGlobalCorrectVec(branchWayIdx) := t1_writeTakenVec(i) ===
        t1_meta.debug_scGlobalTakenVec.get(branchWayIdx) && t1_commonHR.valid
      scGlobalWrongVec(branchWayIdx) := t1_writeTakenVec(i) =/=
        t1_meta.debug_scGlobalTakenVec.get(branchWayIdx) && t1_commonHR.valid
      scBWCorrectVec(branchWayIdx) := t1_writeTakenVec(i) ===
        t1_meta.debug_scBWTakenVec.get(branchWayIdx) && t1_commonHR.valid
      scBWWrongVec(branchWayIdx) := t1_writeTakenVec(i) =/=
        t1_meta.debug_scBWTakenVec.get(branchWayIdx) && t1_commonHR.valid

      scImliCorrectVec(branchWayIdx) := t1_writeTakenVec(i) === t1_meta.debug_scImliTakenVec.get(branchWayIdx)
      scImliWrongVec(branchWayIdx)   := t1_writeTakenVec(i) =/= t1_meta.debug_scImliTakenVec.get(branchWayIdx)
      scBiasCorrectVec(branchWayIdx) := t1_writeTakenVec(i) === t1_meta.debug_scBiasTakenVec.get(branchWayIdx)
      scBiasWrongVec(branchWayIdx)   := t1_writeTakenVec(i) =/= t1_meta.debug_scBiasTakenVec.get(branchWayIdx)
      scSemCrcuCorrectVec(branchWayIdx) :=
        (t1_writeTakenVec(i) === t1_meta.debug_scSemCrcuTakenVec.get(branchWayIdx)) && t1_semCrcuValid
      scSemCrcuWrongVec(branchWayIdx) :=
        (t1_writeTakenVec(i) =/= t1_meta.debug_scSemCrcuTakenVec.get(branchWayIdx)) && t1_semCrcuValid
      scSemPpuCorrectVec(branchWayIdx) :=
        (t1_writeTakenVec(i) === t1_meta.debug_scSemPpuTakenVec.get(branchWayIdx)) && t1_semPpuValid
      scSemPpuWrongVec(branchWayIdx) :=
        (t1_writeTakenVec(i) =/= t1_meta.debug_scSemPpuTakenVec.get(branchWayIdx)) && t1_semPpuValid

      val speFlippedSc = t1_meta.scPred(branchWayIdx) =/= t1_meta.debug_scNoSpeTakenVec.get(branchWayIdx)
      speFlipScCorrectVec(branchWayIdx) := speFlippedSc && (t1_writeTakenVec(i) === t1_meta.scPred(branchWayIdx))
      speFlipScWrongVec(branchWayIdx)   := speFlippedSc && (t1_writeTakenVec(i) =/= t1_meta.scPred(branchWayIdx))

      scUsedVec(branchWayIdx) := true.B
    }.otherwise {
      scNotUsedVec(branchWayIdx) := !t1_meta.useScPred(branchWayIdx) && t1_writeValidVec(i)
    }
  }
  // foreach prediction result lane
  for (i <- 0 until NumBtbResultEntries) {
    XSPerfAccumulate(s"sc_correct_tage_wrong${i}", scCorrectVec(i) && tageWrongVec(i))
    XSPerfAccumulate(s"sc_wrong_tage_correct${i}", scWrongVec(i) && tageCorrectVec(i))
    XSPerfAccumulate(s"sc_correct_tage_correct${i}", scCorrectVec(i) && tageCorrectVec(i))
    XSPerfAccumulate(s"sc_wrong_tage_wrong${i}", scWrongVec(i) && tageWrongVec(i))

    XSPerfAccumulate(s"t1_use_sc${i}", scUsedVec(i))
    XSPerfAccumulate(s"t1_not_use_sc${i}", scNotUsedVec(i))

    XSPerfAccumulate(s"sc_path_correct${i}", scPathCorrectVec(i))
    XSPerfAccumulate(s"sc_path_wrong${i}", scPathWrongVec(i))
    XSPerfAccumulate(s"sc_global_correct${i}", scGlobalCorrectVec(i))
    XSPerfAccumulate(s"sc_global_wrong${i}", scGlobalWrongVec(i))
    XSPerfAccumulate(s"sc_bw_correct${i}", scBWCorrectVec(i))
    XSPerfAccumulate(s"sc_bw_wrong${i}", scBWWrongVec(i))
    XSPerfAccumulate(s"sc_imli_correct${i}", scImliCorrectVec(i))
    XSPerfAccumulate(s"sc_imli_wrong${i}", scImliWrongVec(i))
    XSPerfAccumulate(s"sc_bias_correct${i}", scBiasCorrectVec(i))
    XSPerfAccumulate(s"sc_bias_wrong${i}", scBiasWrongVec(i))
  }

  // foreach physical table way
  for (i <- 0 until NumWays) {
    val pChange = t1_oldPathEntries.zip(t1_writePathEntryVec).map {
      case (oldEntries, writeEntries) =>
        oldEntries(i).ctr =/= writeEntries(i).ctr
    }.reduce(_ || _) && PathEnable.B
    val gChange = t1_oldGlobalEntries.zip(t1_writeGlobalEntryVec).map {
      case (oldEntries, writeEntries) =>
        oldEntries(i).ctr =/= writeEntries(i).ctr
    }.reduce(_ || _) && GlobalEnable.B
    // val bChange =
    //   (t1_oldBiasEntries(i).ctr.value =/= t1_writeBiasEntryVec(i).ctr.value) && t1_writeBiasWayMask(i) && BiasEnable.B
    changeVec(i) := pChange || gChange

    XSPerfAccumulate(s"path_table_change${i}", t1_writeValid && pChange)
    XSPerfAccumulate(s"global_table_change${i}", t1_writeValid && gChange)
    // XSPerfAccumulate(s"bias_table_change${i}", t1_writeValid && bChange)
    XSPerfAccumulate(s"sc_train${i}", t1_writeValid && changeVec(i))
  }

  XSPerfSeqAccumulate(
    "total",
    t1_writeValid,
    Seq(
      ("sc_train", changeVec.reduce(_ || _)),
      ("train_use_sc", trainUseScVec.reduce(_ || _)),
      ("pred_use_sc", t1_meta.useScPred.reduce(_ || _))
    )
  )

  XSPerfAccumulate(
    s"total_sc_correct_tage_wrong",
    scCorrectVec zip tageWrongVec map { case (scC, tageW) => scC && tageW } reduce (_ || _)
  )
  XSPerfAccumulate(
    s"total_sc_wrong_tage_correct",
    scWrongVec zip tageCorrectVec map { case (scW, tageC) => scW && tageC } reduce (_ || _)
  )
  XSPerfAccumulate(
    s"total_sc_correct_tage_correct",
    scCorrectVec zip tageCorrectVec map { case (scC, tageC) => scC && tageC } reduce (_ || _)
  )
  XSPerfAccumulate(
    s"total_sc_wrong_tage_wrong",
    scWrongVec zip tageWrongVec map { case (scW, tageW) => scW && tageW } reduce (_ || _)
  )
  XSPerfAccumulate(s"total_sc_correct", scCorrectVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_wrong", scWrongVec.reduce(_ || _))
  XSPerfAccumulate(s"total_tage_correct", tageCorrectVec.reduce(_ || _))
  XSPerfAccumulate(s"total_tage_wrong", tageWrongVec.reduce(_ || _))

  XSPerfAccumulate(s"total_sc_path_correct", scPathCorrectVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_path_wrong", scPathWrongVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_global_correct", scGlobalCorrectVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_global_wrong", scGlobalWrongVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_bw_correct", scBWCorrectVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_bw_wrong", scBWWrongVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_imli_correct", scImliCorrectVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_imli_wrong", scImliWrongVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_bias_correct", scBiasCorrectVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_bias_wrong", scBiasWrongVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_sem_crcu_correct", scSemCrcuCorrectVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_sem_crcu_wrong", scSemCrcuWrongVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_sem_ppu_correct", scSemPpuCorrectVec.reduce(_ || _))
  XSPerfAccumulate(s"total_sc_sem_ppu_wrong", scSemPpuWrongVec.reduce(_ || _))
  XSPerfAccumulate(s"total_spe_flip_sc_correct", speFlipScCorrectVec.reduce(_ || _))
  XSPerfAccumulate(s"total_spe_flip_sc_wrong", speFlipScWrongVec.reduce(_ || _))

  XSPerfAccumulate(s"threshold_try_overflow", t1_writeValid && t1_thresholdOverflowVec.reduce(_ || _))
  XSPerfAccumulate(s"threshold_try_underflow", t1_writeValid && t1_thresholdUnderflowVec.reduce(_ || _))

  dontTouch(s2_sumPercsum)
  dontTouch(s2_totalPercsum)
  dontTouch(s2_hitMask)
  dontTouch(s2_scPred)
  dontTouch(s2_useScPred)
  dontTouch(t1_branchesWayIdxVec)
  dontTouch(t1_writeThresVec)
  dontTouch(t1_meta)
  dontTouch(scCorrectVec)
  dontTouch(scWrongVec)

  private val sc_path_predIdx_diff_trainIdx = t1_writeValid && (t1_meta.debug_predPathIdx.get.zip(t1_pathSetIdx).map {
    case (predIdx, trainIdx) => predIdx =/= trainIdx
  }.reduce(_ || _))
  private val sc_global_predIdx_diff_trainIdx =
    t1_writeValid && (t1_meta.debug_predGlobalIdx.get.zip(t1_globalSetIdx).map {
      case (predIdx, trainIdx) => predIdx =/= trainIdx
    }.reduce(_ || _))
  private val sc_bias_predIdx_diff_trainIdx = t1_writeValid && (t1_meta.debug_predBiasIdx.get =/= t1_biasSetIdx)

  dontTouch(sc_path_predIdx_diff_trainIdx)
  dontTouch(sc_global_predIdx_diff_trainIdx)
  dontTouch(sc_bias_predIdx_diff_trainIdx)

  XSPerfAccumulate("sc_global_table_invalid", s0_fire && !s0_commonHR.valid)
  XSPerfAccumulate("sc_global_table_valid", s0_fire && s0_commonHR.valid)
  XSPerfAccumulate("sc_path_predIdx_diff_trainIdx", sc_path_predIdx_diff_trainIdx)
  XSPerfAccumulate("sc_global_predIdx_diff_trainIdx", sc_global_predIdx_diff_trainIdx)
  XSPerfAccumulate("sc_bias_predIdx_diff_trainIdx", sc_bias_predIdx_diff_trainIdx)

  /* *** Sc Trace *** */
  private val scTraceVec = Wire(Vec(ResolveEntryBranchNumber, Valid(new ScConditionalBranchTrace)))
  scTraceVec.zipWithIndex.foreach { case (trace, i) =>
    val predWayIdx  = t1_branchesScIdxVec(i)
    val tableWayIdx = t1_branchesWayIdxVec(i)
    trace.valid        := t1_writeValidVec(i)
    trace.bits.startPc := t1_startPc
    trace.bits.cfiPc   := t1_branches(i).bits.debug_realCfiPc.getOrElse(0.U(VAddrBits.W))

    trace.bits.providerValid := t1_meta.tagePredValid(predWayIdx)
    trace.bits.providerTaken := t1_meta.tagePred(predWayIdx)
    trace.bits.providerCtr   := t1_meta.tageCtr(predWayIdx)

    trace.bits.pathResp   := VecInit(t1_oldPathEntries.map(v => v(tableWayIdx).asUInt))
    trace.bits.globalResp := VecInit(t1_oldGlobalEntries.map(v => v(tableWayIdx).asUInt))
    val biasWayIdx = Cat(tableWayIdx, t1_oldBiasLowBits(predWayIdx))
    trace.bits.biasResp := t1_oldBiasEntries(biasWayIdx).asUInt

    trace.bits.sumAboveThres := t1_meta.sumAboveThres(predWayIdx)
    trace.bits.scPred        := t1_meta.scPred(predWayIdx)
    trace.bits.useSc         := t1_meta.useScPred(predWayIdx)

    trace.bits.actualTaken := t1_writeTakenVec(i)
    trace.bits.mispredict  := t1_branches(i).bits.mispredict

    trace.bits.scCorrectTageWrong   := scCorrectVec(predWayIdx) && tageWrongVec(predWayIdx)
    trace.bits.scWrongTageCorrect   := scWrongVec(predWayIdx) && tageCorrectVec(predWayIdx)
    trace.bits.scCorrectTageCorrect := scCorrectVec(predWayIdx) && tageCorrectVec(predWayIdx)
    trace.bits.scWrongTageWrong     := scWrongVec(predWayIdx) && tageWrongVec(predWayIdx)
    trace.bits.scWrong              := scWrongVec(predWayIdx)
    trace.bits.scCorrect            := scCorrectVec(predWayIdx)

  }

  private val scTraceDBTables = (0 until ResolveEntryBranchNumber).map { i =>
    ChiselDB.createTable(s"scCondTrace_${i}", new ScConditionalBranchTrace, EnableScTrace)
  }
  scTraceDBTables.zip(scTraceVec).foreach { case (dbTable, condTrace) =>
    dbTable.log(
      data = condTrace.bits,
      en = condTrace.valid,
      clock = clock,
      reset = reset
    )
  }
}
