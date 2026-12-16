module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 14656 through 14719
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨713,247,246,76,6,6⟩,.distance 4 1),
  (⟨713,248,246,76,6,6⟩,.distance 4 1),
  (⟨713,247,252,76,6,6⟩,.distance 4 1),
  (⟨713,248,252,76,6,6⟩,.distance 4 1),
  (⟨1313,247,246,76,6,6⟩,.distance 4 1),
  (⟨1313,248,246,76,6,6⟩,.distance 4 1),
  (⟨1313,253,246,76,6,6⟩,.distance 4 1),
  (⟨1313,254,246,76,6,6⟩,.distance 4 1),
  (⟨1313,247,252,76,6,6⟩,.distance 4 1),
  (⟨1313,248,252,76,6,6⟩,.distance 4 1),
  (⟨1314,247,246,76,6,6⟩,.distance 4 1),
  (⟨1314,248,246,76,6,6⟩,.distance 4 1),
  (⟨1314,253,246,76,6,6⟩,.distance 4 1),
  (⟨1314,254,246,76,6,6⟩,.distance 4 1),
  (⟨1314,247,252,76,6,6⟩,.distance 4 1),
  (⟨1314,248,252,76,6,6⟩,.distance 4 1),
  (⟨720,247,246,76,6,6⟩,.distance 4 1),
  (⟨720,248,246,76,6,6⟩,.distance 4 1),
  (⟨1315,247,246,76,6,6⟩,.distance 4 1),
  (⟨1315,248,246,76,6,6⟩,.distance 4 1),
  (⟨1315,253,246,76,6,6⟩,.distance 4 1),
  (⟨1315,254,246,76,6,6⟩,.distance 4 1),
  (⟨1315,247,252,76,6,6⟩,.distance 4 1),
  (⟨1315,248,252,76,6,6⟩,.distance 4 1)]
private def g1 : List (RowSpec × Method) := [
  (⟨1316,247,246,76,6,6⟩,.distance 4 1),
  (⟨1316,248,246,76,6,6⟩,.distance 4 1),
  (⟨1316,253,246,76,6,6⟩,.distance 4 1),
  (⟨1316,254,246,76,6,6⟩,.distance 4 1),
  (⟨1316,247,252,76,6,6⟩,.distance 4 1),
  (⟨1316,248,252,76,6,6⟩,.distance 4 1),
  (⟨1317,247,246,76,6,6⟩,.distance 4 1),
  (⟨1317,248,246,76,6,6⟩,.distance 4 1),
  (⟨1317,253,246,76,6,6⟩,.distance 4 1),
  (⟨1317,254,246,76,6,6⟩,.distance 4 1)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 14656 64 19378972168844533151241255779379871808758578059260234715385054314636303860394511523359866659065785750921921965072448 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part229 (i : Nat) (lo : 14656≤i) (hi : i<14720) : CachedGap i :=
  block_sound 14656 64 19378972168844533151241255779379871808758578059260234715385054314636303860394511523359866659065785750921921965072448 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
