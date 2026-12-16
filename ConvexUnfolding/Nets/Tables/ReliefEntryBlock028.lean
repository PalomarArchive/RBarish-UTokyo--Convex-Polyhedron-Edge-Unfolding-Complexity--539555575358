module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1792 through 1855
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨798,32,19,5,4,5⟩,.modular [(4,19653646315687635883691549)]),
  (⟨798,33,19,5,4,5⟩,.modular [(3,19058057010738276722596)]),
  (⟨799,20,31,5,4,5⟩,.modular [(3,316328776095879561609869)]),
  (⟨799,21,31,5,4,5⟩,.modular [(4,25730112533952499285892522)]),
  (⟨799,32,19,5,4,5⟩,.modular [(4,25730112533952499285892522)]),
  (⟨799,33,19,5,4,5⟩,.modular [(3,316328776095879561609869)]),
  (⟨800,20,31,5,4,5⟩,.modular [(3,48754742079898832860075)]),
  (⟨800,21,31,5,4,5⟩,.modular [(4,14758075837271466634153248)]),
  (⟨800,32,19,5,4,5⟩,.modular [(4,14758075837271466634153248)]),
  (⟨800,33,19,5,4,5⟩,.modular [(3,48754742079898832860075)]),
  (⟨801,20,31,5,4,5⟩,.modular [(3,259334186705634625633809)]),
  (⟨801,21,31,5,4,5⟩,.modular [(4,8680356027979296710127166)]),
  (⟨801,32,19,5,4,5⟩,.modular [(4,8680356027979296710127166)]),
  (⟨801,33,19,5,4,5⟩,.modular [(3,259334186705634625633809)])]
private def g1 : List (RowSpec × Method) := [
  (⟨380,20,31,5,4,5⟩,.modular [(3,38339081585644332907955)]),
  (⟨380,21,31,5,4,5⟩,.modular [(4,20111222874748772882326657)]),
  (⟨380,32,19,5,4,5⟩,.modular [(4,20111222874748772882326657)]),
  (⟨380,33,19,5,4,5⟩,.modular [(3,38339081585644332907955)]),
  (⟨381,20,31,5,4,5⟩,.modular [(3,19858288407526200181438)]),
  (⟨381,21,31,5,4,5⟩,.modular [(4,25730112534070348620504617)]),
  (⟨381,32,19,5,4,5⟩,.modular [(4,25730112534070348620504617)]),
  (⟨381,33,19,5,4,5⟩,.modular [(3,19858288407526200181438)]),
  (⟨834,20,31,5,4,5⟩,.modular [(8,330589640644597171214316)]),
  (⟨834,21,31,5,4,5⟩,.modular [(6,26399983702289730648812741)]),
  (⟨834,32,19,5,4,5⟩,.modular [(6,26399983702289730648812741)]),
  (⟨834,33,19,5,4,5⟩,.modular [(8,330589640644597171214316)])]
private def g2 : List (RowSpec × Method) := [
  (⟨835,20,31,5,4,5⟩,.modular [(3,64627640144873586033305)]),
  (⟨835,21,31,5,4,5⟩,.modular [(4,21308511053056462423344809)]),
  (⟨835,32,19,5,4,5⟩,.modular [(4,21308511053056462423344809)]),
  (⟨835,33,19,5,4,5⟩,.modular [(3,64627640144873586033305)])]
private def rows : List (RowSpec × Method) := g0++(g1++(g2))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1792 64 18127504059109329725834064590615018880594302607661173378838669527180879468486153869401133517568434361159393728528448 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p2 : rowsOK g2=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 p2))

theorem part028 (i : Nat) (lo : 1792≤i) (hi : i<1856) : CachedGap i :=
  block_sound 1792 64 18127504059109329725834064590615018880594302607661173378838669527180879468486153869401133517568434361159393728528448 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
