module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 2048 through 2111
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨885,20,31,5,4,5⟩,.modular [(3,57727479824532591801844)]),
  (⟨885,21,31,5,4,5⟩,.modular [(4,8281689461454907792806079)]),
  (⟨885,32,19,5,4,5⟩,.modular [(4,8281689461454907792806079)]),
  (⟨885,33,19,5,4,5⟩,.modular [(3,57727479824532591801844)]),
  (⟨878,20,31,5,4,5⟩,.modular [(3,138624369170933995280243)]),
  (⟨878,21,31,5,4,5⟩,.modular [(4,13748921911598961102492485)]),
  (⟨878,32,19,5,4,5⟩,.modular [(4,13748921911598961102492485)]),
  (⟨878,33,19,5,4,5⟩,.modular [(3,138624369170933995280243)]),
  (⟨876,20,31,5,4,5⟩,.modular [(3,201196366881121900182151)]),
  (⟨876,21,31,5,4,5⟩,.modular [(4,5403393824093306208529466)]),
  (⟨876,32,19,5,4,5⟩,.modular [(4,5403393824093306208529466)]),
  (⟨876,33,19,5,4,5⟩,.modular [(3,201196366881121900182151)])]
private def g1 : List (RowSpec × Method) := [
  (⟨879,20,31,5,4,5⟩,.modular [(3,232967229387861885812020)]),
  (⟨879,21,31,5,4,5⟩,.modular [(4,605072266285643782810484)]),
  (⟨879,32,19,5,4,5⟩,.modular [(4,605072266285643782810484)]),
  (⟨879,33,19,5,4,5⟩,.modular [(3,232967229387861885812020)]),
  (⟨877,20,31,5,4,5⟩,.modular [(3,145904408519590879137585)]),
  (⟨877,21,31,5,4,5⟩,.modular [(4,9445699086658893591082958)]),
  (⟨877,32,19,5,4,5⟩,.modular [(4,9445699086658893591082958)]),
  (⟨877,33,19,5,4,5⟩,.modular [(3,145904408519590879137585)]),
  (⟨889,20,31,5,4,5⟩,.modular [(3,163112062311929655253083)]),
  (⟨889,21,31,5,4,5⟩,.modular [(4,6578623959125078639251427)]),
  (⟨889,32,19,5,4,5⟩,.modular [(4,6578623959125078639251427)]),
  (⟨889,33,19,5,4,5⟩,.modular [(3,163112062311929655253083)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 2048 64 14374932040405093610378917914410865184872652479426147915847677270901238463744579646582949057806870027345887515910208 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part032 (i : Nat) (lo : 2048≤i) (hi : i<2112) : CachedGap i :=
  block_sound 2048 64 14374932040405093610378917914410865184872652479426147915847677270901238463744579646582949057806870027345887515910208 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
