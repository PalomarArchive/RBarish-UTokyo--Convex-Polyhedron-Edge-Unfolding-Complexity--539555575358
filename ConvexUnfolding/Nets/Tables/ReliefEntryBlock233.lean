module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 14912 through 14975
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨1469,253,246,76,6,6⟩,.distance 4 1),
  (⟨1469,254,246,76,6,6⟩,.distance 4 1),
  (⟨1469,253,252,76,6,6⟩,.distance 4 1),
  (⟨1469,254,252,76,6,6⟩,.distance 4 1),
  (⟨1469,247,252,76,6,6⟩,.distance 4 1),
  (⟨1469,248,252,76,6,6⟩,.distance 4 1),
  (⟨1470,247,252,76,6,6⟩,.distance 4 1),
  (⟨1470,248,252,76,6,6⟩,.distance 4 1),
  (⟨1470,253,252,76,6,6⟩,.distance 4 1),
  (⟨1470,254,252,76,6,6⟩,.distance 4 1),
  (⟨1470,253,246,76,6,6⟩,.distance 4 1),
  (⟨1470,254,246,76,6,6⟩,.distance 4 1),
  (⟨1100,250,249,77,6,6⟩,.distance 4 1),
  (⟨1100,251,249,77,6,6⟩,.distance 4 1),
  (⟨410,250,249,77,6,6⟩,.distance 4 1),
  (⟨410,251,249,77,6,6⟩,.distance 4 1),
  (⟨1102,250,249,77,6,6⟩,.distance 4 1),
  (⟨1102,251,249,77,6,6⟩,.distance 4 1),
  (⟨0,41,40,7,6,6⟩,.distance 4 1),
  (⟨0,0,40,7,6,6⟩,.modular []),
  (⟨1,41,40,7,6,6⟩,.distance 4 1),
  (⟨1,0,40,7,6,6⟩,.modular [])]
private def g1 : List (RowSpec × Method) := [
  (⟨2,41,40,7,6,6⟩,.distance 4 1),
  (⟨2,0,40,7,6,6⟩,.modular []),
  (⟨3,41,40,7,6,6⟩,.distance 4 1),
  (⟨3,0,40,7,6,6⟩,.modular [])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 14912 64 15626094765047642377465563809158940531303316972112078221611535775447657438684501069038761180082138277137252392640576 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part233 (i : Nat) (lo : 14912≤i) (hi : i<14976) : CachedGap i :=
  block_sound 14912 64 15626094765047642377465563809158940531303316972112078221611535775447657438684501069038761180082138277137252392640576 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
