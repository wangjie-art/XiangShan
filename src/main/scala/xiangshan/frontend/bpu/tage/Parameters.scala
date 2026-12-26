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

package xiangshan.frontend.bpu.tage

import chisel3._
import chisel3.util._
import xiangshan.frontend.bpu.HasBpuParameters
import xiangshan.frontend.bpu.TageTableInfo

case class TageParameters(
    TableInfos: Seq[TageTableInfo] = Seq(
      // TageTableInfo(Size, NumWays, HistoryLength)
      // Size = NumSets * NumWays * NumBanks
      // Phase 4fix14b: SEMANTAGE Bank-Dense 12-table TAGE (45,056 entries, +37.5% capacity, history 4..950, ratio ~1.63)
      // Aligns with SEMANTAGE +33.3% bank density; keeps 512/256-set 4-bank SRAM depth for 3.0 GHz STA (NumTables=12 <= 15)
      new TageTableInfo(4096, 2, 4),
      new TageTableInfo(4096, 2, 7),
      new TageTableInfo(4096, 2, 12),
      new TageTableInfo(4096, 2, 20),
      new TageTableInfo(4096, 2, 33),
      new TageTableInfo(4096, 2, 55),
      new TageTableInfo(4096, 2, 92),
      new TageTableInfo(4096, 2, 153),
      new TageTableInfo(4096, 2, 255),
      new TageTableInfo(4096, 2, 425),
      new TageTableInfo(2048, 2, 680),
      new TageTableInfo(2048, 2, 950)
    ),
    NumBanks:              Int = 4, // to alleviate read-write conflicts in single-port SRAM
    TagWidth:              Int = 13,
    TakenCtrWidth:         Int = 3,
    UsefulCtrWidth:        Int = 2,
    UsefulCtrInitValue:    Int = 0,
    NumUsefulCtrSramFolds: Int = 8,
    WriteBufferSize:       Int = 4,
    UsefulResetCtrWidth:   Int = 8,
    UseAltOnNaWidth:       Int = 5,
    EnableTageTrace:       Boolean = false
) {}

trait HasTageParameters extends HasBpuParameters {
  def tageParameters: TageParameters = bpuParameters.tageParameters

  def NumBanks:           Int = tageParameters.NumBanks
  def BankIdxWidth:       Int = log2Ceil(NumBanks)
  def TagWidth:           Int = tageParameters.TagWidth
  def TakenCtrWidth:      Int = tageParameters.TakenCtrWidth
  def UsefulCtrWidth:     Int = tageParameters.UsefulCtrWidth
  def UsefulCtrInitValue: Int = tageParameters.UsefulCtrInitValue
  def WriteBufferSize:    Int = tageParameters.WriteBufferSize

  def UsefulResetCtrWidth: Int = tageParameters.UsefulResetCtrWidth
  def UseAltOnNaWidth:     Int = tageParameters.UseAltOnNaWidth
  def NumUseAltOnNa:       Int = 2 * NumTables // each table corresponds to two counters
  def UseAltOnNaIdxWidth:  Int = log2Ceil(NumUseAltOnNa)

  def TableInfos: Seq[TageTableInfo] = tageParameters.TableInfos

  def NumTables:     Int = TableInfos.length
  def TableIdxWidth: Int = log2Ceil(NumTables)

  def MaxNumSets:     Int = TableInfos.map(NumSets(_)).max
  def MaxSetIdxWidth: Int = log2Ceil(MaxNumSets)

  def MaxNumWays:     Int = TableInfos.map(_.NumWays).max
  def MaxWayIdxWidth: Int = log2Ceil(MaxNumWays)

  // per table parameters
  def NumSets(implicit info: TageTableInfo): Int = {
    require(NumBanks > 0, "NumBanks must be > 0")
    info.Size / info.NumWays / NumBanks
  }

  def SetIdxWidth(implicit info: TageTableInfo): Int = log2Ceil(NumSets)
  def NumWays(implicit info:     TageTableInfo): Int = info.NumWays
  def WayIdxWidth(implicit info: TageTableInfo): Int = log2Ceil(NumWays)

  def NumUsefulCtrSramFolds: Int = tageParameters.NumUsefulCtrSramFolds

  def EnableTageTrace: Boolean = tageParameters.EnableTageTrace
}
