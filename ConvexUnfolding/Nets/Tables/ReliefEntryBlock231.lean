module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 14784 through 14847
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨684,253,252,76,6,6⟩,.distance 4 1),
  (⟨684,254,252,76,6,6⟩,.distance 4 1),
  (⟨684,253,246,76,6,6⟩,.distance 4 1),
  (⟨684,254,246,76,6,6⟩,.distance 4 1),
  (⟨684,247,252,76,6,6⟩,.distance 4 1),
  (⟨684,248,252,76,6,6⟩,.distance 4 1),
  (⟨1459,247,252,76,6,6⟩,.distance 4 1),
  (⟨1459,248,252,76,6,6⟩,.distance 4 1),
  (⟨1459,253,252,76,6,6⟩,.distance 4 1),
  (⟨1459,254,252,76,6,6⟩,.distance 4 1),
  (⟨1459,253,246,76,6,6⟩,.distance 4 1),
  (⟨1459,254,246,76,6,6⟩,.distance 4 1),
  (⟨1460,247,252,76,6,6⟩,.distance 4 1),
  (⟨1460,248,252,76,6,6⟩,.distance 4 1),
  (⟨1460,253,246,76,6,6⟩,.distance 4 1),
  (⟨1460,254,246,76,6,6⟩,.distance 4 1),
  (⟨1461,247,252,76,6,6⟩,.distance 4 1),
  (⟨1461,248,252,76,6,6⟩,.distance 4 1),
  (⟨1461,253,252,76,6,6⟩,.distance 4 1),
  (⟨1461,254,252,76,6,6⟩,.distance 4 1),
  (⟨1461,253,246,76,6,6⟩,.distance 4 1),
  (⟨1461,254,246,76,6,6⟩,.distance 4 1),
  (⟨1462,247,252,76,6,6⟩,.distance 4 1),
  (⟨1462,248,252,76,6,6⟩,.distance 4 1),
  (⟨1462,253,246,76,6,6⟩,.distance 4 1),
  (⟨1462,254,246,76,6,6⟩,.distance 4 1)]
private def g1 : List (RowSpec × Method) := [
  (⟨1463,247,252,76,6,6⟩,.distance 4 1),
  (⟨1463,248,252,76,6,6⟩,.distance 4 1),
  (⟨1463,253,252,76,6,6⟩,.distance 4 1),
  (⟨1463,254,252,76,6,6⟩,.distance 4 1),
  (⟨1463,253,246,76,6,6⟩,.distance 4 1),
  (⟨1463,254,246,76,6,6⟩,.distance 4 1)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 14784 64 16877562800262356481722974808483056213549415382976878914160680692255676615709015826887915685474875998100323056222272 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part231 (i : Nat) (lo : 14784≤i) (hi : i<14848) : CachedGap i :=
  block_sound 14784 64 16877562800262356481722974808483056213549415382976878914160680692255676615709015826887915685474875998100323056222272 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
