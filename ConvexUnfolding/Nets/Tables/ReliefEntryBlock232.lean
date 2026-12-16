module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 14848 through 14911
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨691,247,252,76,6,6⟩,.distance 4 1),
  (⟨691,248,252,76,6,6⟩,.distance 4 1),
  (⟨691,253,252,76,6,6⟩,.distance 4 1),
  (⟨691,254,252,76,6,6⟩,.distance 4 1),
  (⟨691,253,246,76,6,6⟩,.distance 4 1),
  (⟨691,254,246,76,6,6⟩,.distance 4 1),
  (⟨1464,247,252,76,6,6⟩,.distance 4 1),
  (⟨1464,248,252,76,6,6⟩,.distance 4 1),
  (⟨1464,253,246,76,6,6⟩,.distance 4 1),
  (⟨1464,254,246,76,6,6⟩,.distance 4 1),
  (⟨1465,247,252,76,6,6⟩,.distance 4 1),
  (⟨1465,248,252,76,6,6⟩,.distance 4 1),
  (⟨1465,253,252,76,6,6⟩,.distance 4 1),
  (⟨1465,254,252,76,6,6⟩,.distance 4 1),
  (⟨1465,253,246,76,6,6⟩,.distance 4 1),
  (⟨1465,254,246,76,6,6⟩,.distance 4 1),
  (⟨1466,253,252,76,6,6⟩,.distance 4 1),
  (⟨1466,254,252,76,6,6⟩,.distance 4 1),
  (⟨1466,253,246,76,6,6⟩,.distance 4 1),
  (⟨1466,254,246,76,6,6⟩,.distance 4 1),
  (⟨1466,247,252,76,6,6⟩,.distance 4 1),
  (⟨1466,248,252,76,6,6⟩,.distance 4 1),
  (⟨1467,247,252,76,6,6⟩,.distance 4 1),
  (⟨1467,248,252,76,6,6⟩,.distance 4 1),
  (⟨1467,253,252,76,6,6⟩,.distance 4 1),
  (⟨1467,254,252,76,6,6⟩,.distance 4 1),
  (⟨1467,253,246,76,6,6⟩,.distance 4 1),
  (⟨1467,254,246,76,6,6⟩,.distance 4 1)]
private def g1 : List (RowSpec × Method) := [
  (⟨1468,247,252,76,6,6⟩,.distance 4 1),
  (⟨1468,248,252,76,6,6⟩,.distance 4 1),
  (⟨1468,253,246,76,6,6⟩,.distance 4 1),
  (⟨1468,254,246,76,6,6⟩,.distance 4 1),
  (⟨1469,247,252,76,6,6⟩,.distance 4 1),
  (⟨1469,248,252,76,6,6⟩,.distance 4 1),
  (⟨1469,253,252,76,6,6⟩,.distance 4 1),
  (⟨1469,254,252,76,6,6⟩,.distance 4 1)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 14848 64 21880075928717957874827625542104404503096247501128950294983025314029155329453005789897965781758265832187712982753344 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part232 (i : Nat) (lo : 14848≤i) (hi : i<14912) : CachedGap i :=
  block_sound 14848 64 21880075928717957874827625542104404503096247501128950294983025314029155329453005789897965781758265832187712982753344 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
