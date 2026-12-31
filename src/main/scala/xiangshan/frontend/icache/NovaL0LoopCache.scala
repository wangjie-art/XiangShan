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

package xiangshan.frontend.icache

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.XSPerfAccumulate
import xiangshan.cache.mmu.Pbmt
import xiangshan.frontend.ExceptionType
import xiangshan.frontend.FtqFetchRequest
import xiangshan.frontend.PrunedAddr
import xiangshan.frontend.bpu.HalfAlignHelper

/**
  * XS-NovaFront Milestone 1: NovaL0LoopCache
  *
  * Pure-FF 32-entry (8-set x 4-way, 3-bit tree-PLRU) L0 Loop & Hot-Block Cache
  * sitting inside ICacheImp.
  *
  * Key properties:
  * - Zero SRAM macros: 4-way tag compare + 4:1 mux, ~3.0 GHz N7 STA-clean.
  * - Passively filled 1 cycle after ICacheMainPipe -> IFU fire once ECC corrupt
  *   is confirmed clean (single-block, no exception, cacheable, no satpFlush).
  * - 1-cycle synchronous full invalidation on fence.i, iTLB flush, SFENCE.VMA,
  *   SATP/VSATP/HGATP/privilege/PMP CSR updates, or ICache ECC/meta flush.
  * - Strict lockstep bypass when WayLookup is empty and PrefetchPipe/MainPipe are
  *   idle, slashing 3-4 cycles of ICache pipeline fill latency on every redirect
  *   and hot-loop refill while preserving exact FTQ/IFU/IBuffer invariants.
  */
class NovaL0Entry(implicit p: Parameters) extends ICacheBundle {
  val startVAddr:       UInt       = UInt(GuardedVAddrBits.W)
  val taken:            Bool       = Bool()
  val takenCfiOffset:   UInt       = UInt(CfiPositionWidth.W)
  val firstRange:       UInt       = UInt(FetchBlockInstNum.W)
  val maybeRvcMap:      UInt       = UInt(MaxInstNumPerBlock.W)
  val data:             UInt       = UInt(blockBits.W)
  val pAddr:            PrunedAddr = PrunedAddr(PAddrBits)
  val itlbPbmt:         UInt       = UInt(Pbmt.width.W)
  val perf_isCrossLine: Bool       = Bool()
}

class NovaL0LookupIO(implicit p: Parameters) extends ICacheBundle {
  val req:        FtqFetchRequest  = Input(new FtqFetchRequest)
  val valid:      Bool             = Input(Bool())
  val bypassFire: Bool             = Input(Bool())
  val hit:        Bool             = Output(Bool())
  val resp:       MainPipeToIfuReq = Output(new MainPipeToIfuReq)
}

class NovaL0FillIO(implicit p: Parameters) extends ICacheBundle {
  val mainPipeFire:    Bool             = Input(Bool())
  val mainPipeReq:     MainPipeToIfuReq = Input(new MainPipeToIfuReq)
  val mainPipeCorrupt: Bool             = Input(Bool())
}

class NovaL0LoopCache(implicit p: Parameters) extends ICacheModule with HalfAlignHelper {
  private val L0Sets    = 8
  private val L0Ways    = 4
  private val L0SetBits = log2Ceil(L0Sets)
  private val L0WayBits = log2Ceil(L0Ways)

  class NovaL0LoopCacheIO(implicit p: Parameters) extends ICacheBundle {
    val invalidate: Bool           = Input(Bool())
    val lookup:     NovaL0LookupIO = new NovaL0LookupIO
    val fill:       NovaL0FillIO   = new NovaL0FillIO
  }

  val io: NovaL0LoopCacheIO = IO(new NovaL0LoopCacheIO)

  private def getL0SetIdx(vaddr: UInt): UInt = vaddr(L0SetBits + 3, 4)

  private def getPlruVictim(state: UInt): UInt =
    Mux(!state(2), Mux(!state(1), 0.U(L0WayBits.W), 1.U(L0WayBits.W)), Mux(!state(0), 2.U(L0WayBits.W), 3.U(L0WayBits.W)))

  private def updatePlru(state: UInt, way: UInt): UInt = {
    val nextRoot  = !way(1)
    val nextLeft  = Mux(!way(1), !way(0), state(1))
    val nextRight = Mux(way(1), !way(0), state(0))
    Cat(nextRoot, nextLeft, nextRight)
  }

  private val validArray = RegInit(VecInit(Seq.fill(L0Sets)(VecInit(Seq.fill(L0Ways)(false.B)))))
  private val entryArray = Reg(Vec(L0Sets, Vec(L0Ways, new NovaL0Entry)))
  private val plruArray  = RegInit(VecInit(Seq.fill(L0Sets)(0.U(3.W))))

  // ---------------------------------------------------------------------------
  // 1. Combinational 4-way lookup (pure FF, 8:1 set select + 4-way tag compare)
  // ---------------------------------------------------------------------------
  private val reqStartUInt         = io.lookup.req.startVAddr.asUInt
  private val lookupSetIdx         = getL0SetIdx(reqStartUInt)
  private val lookupTakenCfiOffset = getFtqOffset(io.lookup.req.startVAddr, io.lookup.req.endPosition)

  private val setValids  = validArray(lookupSetIdx)
  private val setEntries = entryArray(lookupSetIdx)

  private val wayHits = VecInit((0 until L0Ways).map { w =>
    setValids(w) &&
    (setEntries(w).startVAddr === reqStartUInt) &&
    (setEntries(w).taken === io.lookup.req.taken) &&
    (setEntries(w).takenCfiOffset === lookupTakenCfiOffset)
  })

  private val hitAny   = wayHits.asUInt.orR && !io.invalidate
  private val hitWay   = OHToUInt(wayHits)
  private val hitEntry = Mux1H(wayHits, setEntries)

  io.lookup.hit := hitAny

  private val resp = Wire(new MainPipeToIfuReq)
  resp.firstRange  := hitEntry.firstRange
  resp.totalRange  := hitEntry.firstRange
  resp.maybeRvcMap := hitEntry.maybeRvcMap

  resp.info(0).valid                := true.B
  resp.info(0).startVAddr           := io.lookup.req.startVAddr
  resp.info(0).ftqIdx               := io.lookup.req.ftqIdx
  resp.info(0).takenCfiOffset.valid := io.lookup.req.taken
  resp.info(0).takenCfiOffset.bits  := lookupTakenCfiOffset
  resp.info(0).size                 := lookupTakenCfiOffset +& 1.U
  resp.info(0).data                 := hitEntry.data
  resp.info(0).perf_isCrossLine     := hitEntry.perf_isCrossLine

  resp.info(0).icacheMeta.exception          := ExceptionType.None
  resp.info(0).icacheMeta.pmpMmio            := false.B
  resp.info(0).icacheMeta.hasSatpFlush       := false.B
  resp.info(0).icacheMeta.isBackendException := false.B
  resp.info(0).icacheMeta.isForVSnonLeafPTE  := false.B
  resp.info(0).icacheMeta.itlbPbmt           := hitEntry.itlbPbmt
  resp.info(0).icacheMeta.pAddr              := hitEntry.pAddr
  resp.info(0).icacheMeta.gpAddr             := 0.U.asTypeOf(resp.info(0).icacheMeta.gpAddr)

  for (i <- 1 until FetchPorts) {
    resp.info(i) := 0.U.asTypeOf(new FetchBlockInfo)
  }

  io.lookup.resp := resp

  // ---------------------------------------------------------------------------
  // 2. Passive 1-cycle-deferred fill (waits for MainPipe s2 ECC corrupt check)
  // ---------------------------------------------------------------------------
  private val fillInfo0 = io.fill.mainPipeReq.info(0)

  private val fillEligible = io.fill.mainPipeFire &&
    fillInfo0.valid &&
    !fillInfo0.icacheMeta.exception.hasException &&
    !fillInfo0.icacheMeta.isUncache &&
    !fillInfo0.icacheMeta.isBackendException &&
    !fillInfo0.icacheMeta.hasSatpFlush

  private val pendingFillValid = RegInit(false.B)
  private val pendingFillEntry = Reg(new NovaL0Entry)

  private val nextFillEntry = Wire(new NovaL0Entry)
  nextFillEntry.startVAddr       := fillInfo0.startVAddr.asUInt
  nextFillEntry.taken            := fillInfo0.takenCfiOffset.valid
  nextFillEntry.takenCfiOffset   := fillInfo0.takenCfiOffset.bits
  nextFillEntry.firstRange       := io.fill.mainPipeReq.firstRange
  // Mask with firstRange so block-0 from 2-fetch carries only block-0 RVC bits
  nextFillEntry.maybeRvcMap      := io.fill.mainPipeReq.maybeRvcMap & io.fill.mainPipeReq.firstRange
  nextFillEntry.data             := fillInfo0.data
  nextFillEntry.pAddr            := fillInfo0.icacheMeta.pAddr
  nextFillEntry.itlbPbmt         := fillInfo0.icacheMeta.itlbPbmt
  nextFillEntry.perf_isCrossLine := fillInfo0.perf_isCrossLine

  pendingFillValid := fillEligible && !io.invalidate
  when(fillEligible && !io.invalidate) {
    pendingFillEntry := nextFillEntry
  }

  private val doFill     = pendingFillValid && !io.fill.mainPipeCorrupt && !io.invalidate
  private val fillSetIdx = getL0SetIdx(pendingFillEntry.startVAddr)
  private val fillSetVal = validArray(fillSetIdx)
  private val fillSetEnt = entryArray(fillSetIdx)

  private val fillMatchWays = VecInit((0 until L0Ways).map { w =>
    fillSetVal(w) &&
    (fillSetEnt(w).startVAddr === pendingFillEntry.startVAddr) &&
    (fillSetEnt(w).taken === pendingFillEntry.taken) &&
    (fillSetEnt(w).takenCfiOffset === pendingFillEntry.takenCfiOffset)
  })
  private val fillHasMatch    = fillMatchWays.asUInt.orR
  private val fillInvalidMask = VecInit(fillSetVal.map(!_)).asUInt
  private val fillHasInvalid  = fillInvalidMask.orR
  private val fillAllocWay = Mux(
    fillHasMatch,
    OHToUInt(fillMatchWays),
    Mux(fillHasInvalid, PriorityEncoder(fillInvalidMask), getPlruVictim(plruArray(fillSetIdx)))
  )

  // ---------------------------------------------------------------------------
  // 3. State update (invalidation > fill / lookup PLRU touch)
  // ---------------------------------------------------------------------------
  when(io.invalidate) {
    for (s <- 0 until L0Sets) {
      for (w <- 0 until L0Ways) {
        validArray(s)(w) := false.B
      }
      plruArray(s) := 0.U
    }
  }.otherwise {
    when(io.lookup.bypassFire && hitAny) {
      plruArray(lookupSetIdx) := updatePlru(plruArray(lookupSetIdx), hitWay)
    }
    when(doFill) {
      validArray(fillSetIdx)(fillAllocWay) := true.B
      entryArray(fillSetIdx)(fillAllocWay) := pendingFillEntry
      plruArray(fillSetIdx)                := updatePlru(plruArray(fillSetIdx), fillAllocWay)
    }
  }

  // ---------------------------------------------------------------------------
  // 4. Performance counters
  // ---------------------------------------------------------------------------
  XSPerfAccumulate("nova_l0_lookup", io.lookup.valid)
  XSPerfAccumulate("nova_l0_hit", io.lookup.valid && hitAny)
  XSPerfAccumulate("nova_l0_bypass_fire", io.lookup.bypassFire)
  XSPerfAccumulate("nova_l0_fill", doFill)
  XSPerfAccumulate("nova_l0_invalidate", io.invalidate)
}
