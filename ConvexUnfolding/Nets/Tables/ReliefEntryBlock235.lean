module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 15040 through 15103
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨959,0,40,7,6,6⟩,.modular []),
  (⟨959,41,40,7,6,6⟩,.distance 4 1),
  (⟨960,41,40,7,6,6⟩,.distance 4 1),
  (⟨960,0,40,7,6,6⟩,.modular []),
  (⟨961,41,40,7,6,6⟩,.distance 4 1),
  (⟨961,0,40,7,6,6⟩,.modular []),
  (⟨962,41,40,7,6,6⟩,.distance 4 1),
  (⟨962,0,40,7,6,6⟩,.modular []),
  (⟨963,41,40,7,6,6⟩,.distance 4 1),
  (⟨963,0,40,7,6,6⟩,.modular [])]
private def g1 : List (RowSpec × Method) := [
  (⟨286,0,40,7,6,6⟩,.modular []),
  (⟨1100,41,40,7,6,6⟩,.distance 4 1),
  (⟨1100,0,40,7,6,6⟩,.modular []),
  (⟨410,41,40,7,6,6⟩,.distance 4 1),
  (⟨410,0,40,7,6,6⟩,.modular []),
  (⟨1102,41,40,7,6,6⟩,.distance 4 1),
  (⟨1102,0,40,7,6,6⟩,.modular []),
  (⟨194,41,40,7,6,6⟩,.distance 4 1),
  (⟨194,0,40,7,6,6⟩,.modular [])]
private def g2 : List (RowSpec × Method) := [
  (⟨589,0,40,7,6,6⟩,.modular [])]
private def rows : List (RowSpec × Method) := g0++(g1++(g2))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 15040 64 11882992032776894588792712464714313271281199358730243508560622627079864855403059154542245331648242033770194220351552 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p2 : rowsOK g2=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 p2))

theorem part235 (i : Nat) (lo : 15040≤i) (hi : i<15104) : CachedGap i :=
  block_sound 15040 64 11882992032776894588792712464714313271281199358730243508560622627079864855403059154542245331648242033770194220351552 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
