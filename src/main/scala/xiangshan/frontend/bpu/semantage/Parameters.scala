// Copyright (c) 2025-2026 Wangjie & XiangShan Integration
// Licensed under Mulan PSL v2.

package xiangshan.frontend.bpu.semantage

import chisel3._
import chisel3.util._
import xiangshan.frontend.bpu.HasBpuParameters

case class SemantageParameters(
    // Master switches (all enabled by default in DefaultConfig for Rev 4.0 maximum integration)
    EnableSpe:                Boolean = true, // Phase 4fix12a: BPU-side Zero-Lag BSSC + Speculative Cross-Block PPU + CRCU/IFFU
    EnableLoopOverride:       Boolean = true,
    EnableShadowPrefetcher:   Boolean = true, // Restored: 11b proved disabling hurt mispred (0.672%->0.691%) & SC (0.208%->0.228%)
    EnableMultiExitUftb:      Boolean = true,
    EnableFtqPartialRollback: Boolean = true,
    EnableS1MiniTage:         Boolean = false,
    EnableAsbAheadCtrl:       Boolean = false,
    EnableTraceCache:         Boolean = true,
    EnableTcTrueBypass:       Boolean = true,
    EnableWayLookupBypass:    Boolean = false, // Phase 2.5: disabled for 3.0 GHz STA (eliminates Meta/ITLB->DataSRAM comb path)
    EnablePredecAutoRepair:   Boolean = true,
    EnableMacroBtb:           Boolean = false, // Phase 9b: Disabled on 20a base to isolate Smart TC Re-Entry + Cold-S1 Overlap (keeps 9a bit-exact MacroBtb fixes intact)

    // Phase 4 (Scheme A): 3-Taken Macro-Block BTB (128 entries, 1W pcMem compatible)
    MacroBtbSets:      Int = 128,
    MacroBtbWays:      Int = 2,
    MacroBtbTagBits:   Int = 14,
    MacroBtbConfWidth: Int = 4,

    // Phase 3: 2-Way Set-Associative S1 Single-Cycle Mini-TAGE (2 x 512 x 2-way x 28b = 7.000 KiB, 3.0 GHz clean)
    MtageBanks:       Int = 2,
    MtageEntries:     Int = 512,
    MtageWays:        Int = 2,
    MtageTagBits:     Int = 9,
    MtageSlots:       Int = 6,
    MtageCtrWidth:    Int = 3,
    MtageGhrT1Len:    Int = 10,
    MtageGhrT2Len:    Int = 28,
    MtageUDecayLog2:  Int = 10,
    MtageS1FwdOnColl: Boolean = false, // S1_FWD_ON_COLL = 0 saves ~20 ps for 3.0 GHz loop

    // Rev 4.0 2-Entry Ahead-Shadow Buffer (ASB) & 1R1W S3 Controller
    AsbEntries:    Int = 2,
    AsbGhrTagBits: Int = 16,

    // Rev 4.0 TC-512 Decoded Trace Cache (128x4 = 512 entries, Dual 16-uop Power-Gated Banks = 64 KiB)
    // + 512 x 66b (4.125 KiB) Closed-Loop SPE Semantic Summary Sideband
    TcSets:        Int = 128,
    TcWays:        Int = 4,
    TcBankUops:    Int = 16,
    TcEpochWidth:  Int = 4,
    TcSpeSumWidth: Int = 66,

    // SPE v2 (Path B PPU + Unified NOS RAS-32/CRCU v2 + IFFU + TC-512 Hot-Path Closed-Loop)
    BrOpCacheSets:    Int = 256,
    BrOpCacheWays:    Int = 8,
    BrOpCacheTagBits: Int = 11,
    GehlSets:         Int = 512, // Phase 4fix10b: 3x512 (9-bit index) replaces 9x128 (7-bit) to cut 64b-feature aliasing by 4x
    GehlWays:         Int = 8,
    GehlCtrWidth:     Int = 6,
    PpuGehlLengths:   Seq[Int] = Seq(16),
    CrcuGehlLengths:  Seq[Int] = Seq(16),
    IffuGehlLengths:  Seq[Int] = Seq(16),
    CallHistLength:   Int = 28,
    CallFpWidth:      Int = 12,
    IndTgtHistLength: Int = 28,
    FlowGhistLength:  Int = 28,
    NosSpecDepth:     Int = 32,
    InitSpeTheta:     Int = 28,
    MinSpeTheta:      Int = 14,
    MaxSpeTheta:      Int = 96,

    // Trimmed 4-way Skewed-Associative Loop Override Predictor (64 entries)
    LoopSets:      Int = 16,
    LoopWays:      Int = 4,
    LoopTagWidth:  Int = 10,
    LoopIterWidth: Int = 10,
    LoopConfWidth: Int = 4,
    LoopAgeWidth:  Int = 3,

    // Rev 4.0 Mode C Macro-Twig Shadow Prefetcher (512x4 DirectSynapse + LeanFork + 256-win <85.15% TC-Hit ITLB Gate)
    ShadowShapeSets:        Int = 256,
    ShadowShapeWays:        Int = 4,
    ShadowShapeTagBits:     Int = 11,
    ShadowDirectSets:       Int = 512,
    ShadowDirectWays:       Int = 4,
    ShadowDirectTagBits:    Int = 12,
    ShadowForkSets:         Int = 128,
    ShadowForkWays:         Int = 2,
    ShadowForkTagBits:      Int = 9,
    ShadowMaxHops:          Int = 6,
    ShadowRecentFilter:     Int = 8,
    ShadowTcWinSize:        Int = 256,
    ShadowTcItlbGateThresh: Int = 248 // Phase 3.2: 248 / 256 = 96.88% (keeps Shadow active on calculix/xalancbmk/gcc/omnetpp)
) {
  require(isPow2(MtageEntries) && MtageBanks == 2 && MtageSlots == 6)
  require(isPow2(TcSets) && TcWays == 4 && TcBankUops == 16)
  require(isPow2(BrOpCacheSets) && isPow2(BrOpCacheWays))
  require(isPow2(GehlSets) && isPow2(GehlWays))
  require(isPow2(LoopSets) && LoopWays == 4)
  require(isPow2(ShadowShapeSets) && isPow2(ShadowDirectSets) && isPow2(ShadowForkSets))
  require(isPow2(MacroBtbSets) && MacroBtbWays == 2)
}

trait HasSemantageParameters extends HasBpuParameters {
  def semantageParams: SemantageParameters = bpuParameters.semantageParameters

  def EnableSemantageSpe:              Boolean = semantageParams.EnableSpe
  def EnableSemantageLoop:             Boolean = semantageParams.EnableLoopOverride
  def EnableSemantageShadowPrefetcher: Boolean = semantageParams.EnableShadowPrefetcher
  def EnableSemantageMultiExitUftb:    Boolean = semantageParams.EnableMultiExitUftb
  def EnableSemantageFtqRollback:      Boolean = semantageParams.EnableFtqPartialRollback
  def EnableSemantageS1MiniTage:       Boolean = semantageParams.EnableS1MiniTage
  def EnableSemantageAsbCtrl:          Boolean = semantageParams.EnableAsbAheadCtrl
  def EnableSemantageTraceCache:       Boolean = semantageParams.EnableTraceCache
  def EnableSemantageTcTrueBypass:     Boolean = semantageParams.EnableTcTrueBypass
  def EnableSemantageWayLookupBypass:  Boolean = semantageParams.EnableWayLookupBypass
  def EnableSemantagePredecAutoRepair: Boolean = semantageParams.EnablePredecAutoRepair
  def EnableSemantageMacroBtb:         Boolean = semantageParams.EnableMacroBtb

  def MacroBtbSets:      Int = semantageParams.MacroBtbSets
  def MacroBtbWays:      Int = semantageParams.MacroBtbWays
  def MacroBtbIdxBits:   Int = log2Ceil(MacroBtbSets)
  def MacroBtbTagBits:   Int = semantageParams.MacroBtbTagBits
  def MacroBtbConfWidth: Int = semantageParams.MacroBtbConfWidth

  def MtageBanks:       Int     = semantageParams.MtageBanks
  def MtageEntries:     Int     = semantageParams.MtageEntries
  def MtageWays:        Int     = semantageParams.MtageWays
  def MtageIdxBits:     Int     = log2Ceil(MtageEntries)
  def MtageTagBits:     Int     = semantageParams.MtageTagBits
  def MtageSlots:       Int     = semantageParams.MtageSlots
  def MtageCtrWidth:    Int     = semantageParams.MtageCtrWidth
  def MtageGhrT1Len:    Int     = semantageParams.MtageGhrT1Len
  def MtageGhrT2Len:    Int     = semantageParams.MtageGhrT2Len
  def MtageUDecayLog2:  Int     = semantageParams.MtageUDecayLog2
  def MtageS1FwdOnColl: Boolean = semantageParams.MtageS1FwdOnColl

  def AsbEntries:    Int = semantageParams.AsbEntries
  def AsbGhrTagBits: Int = semantageParams.AsbGhrTagBits

  def TcSets:        Int = semantageParams.TcSets
  def TcWays:        Int = semantageParams.TcWays
  def TcSetBits:     Int = log2Ceil(TcSets)
  def TcWayBits:     Int = log2Ceil(TcWays)
  def TcLineBits:    Int = TcSetBits + TcWayBits
  def TcBankUops:    Int = semantageParams.TcBankUops
  def TcMaxUops:     Int = TcBankUops * 2
  def TcEpochWidth:  Int = semantageParams.TcEpochWidth
  def TcSpeSumWidth: Int = semantageParams.TcSpeSumWidth

  def BrOpCacheSets:    Int = semantageParams.BrOpCacheSets
  def BrOpCacheWays:    Int = semantageParams.BrOpCacheWays
  def BrOpCacheTagBits: Int = semantageParams.BrOpCacheTagBits

  def SpeGehlSets:     Int      = semantageParams.GehlSets
  def SpeGehlWays:     Int      = semantageParams.GehlWays
  def SpeGehlCtrWidth: Int      = semantageParams.GehlCtrWidth
  def PpuGehlLengths:  Seq[Int] = semantageParams.PpuGehlLengths
  def CrcuGehlLengths: Seq[Int] = semantageParams.CrcuGehlLengths
  def IffuGehlLengths: Seq[Int] = semantageParams.IffuGehlLengths

  def CallHistLength:   Int = semantageParams.CallHistLength
  def CallFpWidth:      Int = semantageParams.CallFpWidth
  def IndTgtHistLength: Int = semantageParams.IndTgtHistLength
  def FlowGhistLength:  Int = semantageParams.FlowGhistLength
  def NosSpecDepth:     Int = semantageParams.NosSpecDepth

  def LoopSets:      Int = semantageParams.LoopSets
  def LoopWays:      Int = semantageParams.LoopWays
  def LoopTagWidth:  Int = semantageParams.LoopTagWidth
  def LoopIterWidth: Int = semantageParams.LoopIterWidth
  def LoopConfWidth: Int = semantageParams.LoopConfWidth
  def LoopAgeWidth:  Int = semantageParams.LoopAgeWidth

  def ShadowShapeSets:        Int = semantageParams.ShadowShapeSets
  def ShadowShapeWays:        Int = semantageParams.ShadowShapeWays
  def ShadowShapeTagBits:     Int = semantageParams.ShadowShapeTagBits
  def ShadowDirectSets:       Int = semantageParams.ShadowDirectSets
  def ShadowDirectWays:       Int = semantageParams.ShadowDirectWays
  def ShadowDirectTagBits:    Int = semantageParams.ShadowDirectTagBits
  def ShadowForkSets:         Int = semantageParams.ShadowForkSets
  def ShadowForkWays:         Int = semantageParams.ShadowForkWays
  def ShadowForkTagBits:      Int = semantageParams.ShadowForkTagBits
  def ShadowMaxHops:          Int = semantageParams.ShadowMaxHops
  def ShadowRecentFilter:     Int = semantageParams.ShadowRecentFilter
  def ShadowTcWinSize:        Int = semantageParams.ShadowTcWinSize
  def ShadowTcItlbGateThresh: Int = semantageParams.ShadowTcItlbGateThresh
}
