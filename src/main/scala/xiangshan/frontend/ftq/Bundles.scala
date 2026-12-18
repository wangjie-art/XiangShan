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

package xiangshan.frontend.ftq

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import utility.HasCircularQueuePtrHelper
import utils.EnumUInt
import xiangshan.frontend.FtqFetchRequest
import xiangshan.frontend.GuardedPc
import xiangshan.frontend.Pc
import xiangshan.frontend.TwoPrefetchCase
import xiangshan.frontend.bpu.BpuMeta
import xiangshan.frontend.bpu.BpuPerfMeta
import xiangshan.frontend.bpu.BranchAttribute
import xiangshan.frontend.bpu.BranchInfo
import xiangshan.frontend.icache.ICacheCacheLineHelper
import xiangshan.frontend.icache.ICacheDataHelper
import xiangshan.frontend.icache.PrefetchReqBundle
import xiangshan.frontend.icache.PrefetchSource

class FtqEntry(implicit p: Parameters) extends FtqBundle {
  val startPc:     GuardedPc = GuardedPc()
  val taken:       Bool      = Bool()
  val endPosition: UInt      = UInt(CfiPositionWidth.W)
  // Phase 4 (Scheme A): True 3-Taken Macro-Block metadata (numSegs = 1, 2, or 3)
  val numSegs:    UInt      = UInt(2.W)
  val seg1Pc:     GuardedPc = GuardedPc()
  val seg2Pc:     GuardedPc = GuardedPc()
  val seg1EndPos: UInt      = UInt(CfiPositionWidth.W)
  val seg2EndPos: UInt      = UInt(CfiPositionWidth.W)
  val seg1Taken:  Bool      = Bool()
  val seg2Taken:  Bool      = Bool()
}

/**
 * Phase 4.1 (Scheme A): 1W Wide-Entry Backend pcMem payload.
 * Preserves strictly 1 write port on CtrlBlock.pcMem while encoding up to 3 Taken segments
 * inside the existing 5-bit ftqOffset space:
 *   - numSegs == 1: seg0 -> [0..31] (64B), base = seg0Pc
 *   - numSegs == 2: seg0 -> [0..15] (32B), seg1 -> [16..31] (32B, base = seg1Pc - 32)
 *   - numSegs == 3: seg0 -> [0..15] (32B), seg1 -> [16..23] (16B, base = seg1Pc - 32), seg2 -> [24..31] (16B, base = seg2Pc - 48)
 */
class FtqPcMemEntry(implicit p: Parameters) extends FtqBundle {
  val seg0Pc:  GuardedPc = GuardedPc()
  val seg1Pc:  GuardedPc = GuardedPc()
  val seg2Pc:  GuardedPc = GuardedPc()
  val numSegs: UInt      = UInt(2.W)

  def segIdOf(ftqOffset: UInt): UInt = {
    Mux(
      numSegs <= 1.U || !ftqOffset(4),
      0.U(2.W),
      Mux(numSegs === 2.U || !ftqOffset(3), 1.U(2.W), 2.U(2.W))
    )
  }

  def adjustedBasePc(ftqOffset: UInt): UInt = {
    val segId = segIdOf(ftqOffset)
    MuxLookup(segId, seg0Pc.toUInt)(Seq(
      0.U -> seg0Pc.toUInt,
      1.U -> (seg1Pc.toUInt - 32.U),
      2.U -> (seg2Pc.toUInt - 48.U)
    ))
  }

  def adjustedBasePcUnGuard(ftqOffset: UInt): UInt = {
    val segId = segIdOf(ftqOffset)
    MuxLookup(segId, seg0Pc.unGuard.toUInt)(Seq(
      0.U -> seg0Pc.unGuard.toUInt,
      1.U -> (seg1Pc.unGuard.toUInt - 32.U),
      2.U -> (seg2Pc.unGuard.toUInt - 48.U)
    ))
  }

  def predTargetForSeg(ftqOffset: UInt, nextEntrySeg0: UInt): UInt = {
    val segId = segIdOf(ftqOffset)
    MuxCase(
      nextEntrySeg0,
      Seq(
        (segId === 0.U && numSegs >= 2.U) -> seg1Pc.unGuard.toUInt,
        (segId === 1.U && numSegs >= 3.U) -> seg2Pc.unGuard.toUInt
      )
    )
  }
}

class MetaEntry(implicit p: Parameters) extends FtqBundle {
  val meta        = new BpuMeta
  val paddingBits = if (meta.getWidth % 4 != 0) Some(UInt((4 - meta.getWidth % 4).W)) else None
}

object ResolveSource extends EnumUInt(2) {
  def Backend: UInt = 0.U(width.W)
  def Ifu:     UInt = 1.U(width.W)
}

class ResolveEntry(implicit p: Parameters) extends FtqBundle {
  val ftqIdx:  FtqPtr = new FtqPtr
  val flushed: Bool   = Bool()
  val startPc: Pc     = Pc()
  // TODO: Reconsider branch number
  val branches: Vec[Valid[BranchInfo]] = Vec(ResolveEntryBranchNumber, Valid(new BranchInfo))
  // used for bptrace & other debug proposes
  val debug_source: UInt = ResolveSource()
}

class PrefetchQueueEntry(implicit p: Parameters) extends FtqBundle {
  val vAddr:  GuardedPc      = GuardedPc()
  val source: PrefetchSource = new PrefetchSource
}

class FtqRead[T <: Data](private val gen: T)(implicit p: Parameters) extends FtqBundle {
  val valid  = Output(Bool())
  val ptr    = Output(new FtqPtr)
  val offset = Output(UInt(FetchBlockInstOffsetWidth.W))
  val data   = Input(gen)
  def apply(valid: Bool, ptr: FtqPtr, offset: UInt) = {
    this.valid  := valid
    this.ptr    := ptr
    this.offset := offset
    this.data
  }
}

class BpuFlushInfo(implicit p: Parameters) extends FtqBundle with HasCircularQueuePtrHelper {
  val s2 = Valid(new FtqPtr)
  val s3 = Valid(new FtqPtr)

  def stage(idx: Int): Valid[FtqPtr] = {
    require(idx >= 2 && idx <= 3)
    idx match {
      case 2 => s2
      case 3 => s3
    }
  }

  private def shouldFlushBy(src: Valid[FtqPtr], idxToFlush: FtqPtr, valid: Bool): Bool =
    valid && src.valid && !isAfter(src.bits, idxToFlush)

  def shouldFlushByStage2(idx: FtqPtr, valid: Bool): Bool = shouldFlushBy(s2, idx, valid)
  def shouldFlushByStage3(idx: FtqPtr, valid: Bool): Bool = shouldFlushBy(s3, idx, valid)
}

class FtqToCtrlIO(implicit p: Parameters) extends FtqBundle {
  // Strictly 1W write to backend wide-entry pcMem
  val wen:     Bool      = Output(Bool())
  val ftqIdx:  UInt      = Output(UInt(FtqPtr.width.W))
  val startPc: GuardedPc = Output(GuardedPc())
  val seg1Pc:  GuardedPc = Output(GuardedPc())
  val seg2Pc:  GuardedPc = Output(GuardedPc())
  val numSegs: UInt      = Output(UInt(2.W))
}

class PerfMeta(implicit p: Parameters) extends FtqBundle {
  val bpuPerf: BpuPerfMeta = new BpuPerfMeta

  // Whether a position is a Control-Flow Instruction
  val isCfi:   Vec[Bool]            = Vec(FetchBlockInstNum, Bool())
  val cfiAttr: Vec[BranchAttribute] = Vec(FetchBlockInstNum, new BranchAttribute)

  // This block mispredicted
  // no matter how many mispredictions happened before, count correct-path only
  val mispredict:           Bool       = Bool()
  val mispredictBranchInfo: BranchInfo = new BranchInfo()
}

class FtqToPrefetchBundle(implicit p: Parameters) extends FtqBundle {
  val req:             Vec[PrefetchReqBundle] = Vec(MaxPrefetchReqNum, new PrefetchReqBundle)
  val twoPrefetchCase: TwoPrefetchCase        = new TwoPrefetchCase
}

class FtqToMainPipeBundle(implicit p: Parameters) extends FtqBundle {
  val req: Vec[FtqFetchRequest] = Vec(MaxFetchReqNum, new FtqFetchRequest)
}

class FtqPrefetchReq(implicit p: Parameters) extends FtqBundle with ICacheCacheLineHelper {
  val startVAddr:    GuardedPc      = GuardedPc()
  val nextLineVAddr: GuardedPc      = GuardedPc()
  val isCrossLine:   Bool           = Bool()
  val vSetIdx:       Vec[UInt]      = Vec(PortNumber, UInt(idxBits.W))
  val source:        PrefetchSource = new PrefetchSource

  def vPageNumber: UInt = startVAddr(GuardedVAddrBits - 1, PageOffsetWidth)

  def fromFtqEntry(entry: FtqEntry): FtqPrefetchReq = {
    startVAddr    := entry.startPc
    nextLineVAddr := entry.startPc + blockBytes.U
    isCrossLine   := super.isCrossLine(startVAddr, entry.endPosition)
    vSetIdx       := VecInit(get_idx(startVAddr), get_idx(startVAddr) + 1.U)
    source        := PrefetchSource.Fdip
    this
  }

  def fromPrefetchQueueEntry(entry: PrefetchQueueEntry): FtqPrefetchReq = {
    startVAddr    := entry.vAddr
    nextLineVAddr := DontCare
    isCrossLine   := false.B
    vSetIdx       := VecInit(get_idx(startVAddr), DontCare)
    source        := entry.source
    this
  }
}

class FtqFetchReq(implicit p: Parameters) extends FtqBundle with ICacheDataHelper {
  val startVAddr:    GuardedPc = GuardedPc()
  val nextLineVAddr: GuardedPc = GuardedPc()
  val taken:         Bool      = Bool()
  val endPosition:   UInt      = UInt(CfiPositionWidth.W)
  val bankSel:       Vec[UInt] = Vec(PortNumber, UInt(DataBanks.W))
  val vSetIdx:       Vec[UInt] = Vec(PortNumber, UInt(idxBits.W))

  def size: UInt = (endPosition +& 1.U) - startVAddr(FetchBlockAlignWidth - 1, instOffsetBits)

  def vPageNumber: UInt = startVAddr(GuardedVAddrBits - 1, PageOffsetWidth)

  def fromFtqEntry(entry: FtqEntry): FtqFetchReq = {
    startVAddr    := entry.startPc
    nextLineVAddr := entry.startPc + blockBytes.U
    taken         := entry.taken
    endPosition   := entry.endPosition
    bankSel       := getBankSel(startVAddr, endPosition)
    vSetIdx       := VecInit(get_idx(startVAddr), get_idx(startVAddr) + 1.U)
    this
  }
}
