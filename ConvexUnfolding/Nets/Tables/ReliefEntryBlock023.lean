module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1472 through 1535
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨350,20,31,5,4,5⟩,.modular [(3,140203025542582774331907)]),
  (⟨350,21,31,5,4,5⟩,.modular [(4,5570817222032192038979391)]),
  (⟨350,32,19,5,4,5⟩,.modular [(4,5570817222032192038979391)]),
  (⟨350,33,19,5,4,5⟩,.modular [(3,140203025542582774331907)]),
  (⟨771,20,31,5,4,5⟩,.modular [(3,175488243973276010165557)]),
  (⟨771,21,31,5,4,5⟩,.modular [(4,11545730627549886942869164)]),
  (⟨771,32,19,5,4,5⟩,.modular [(4,11545730627549886942869164)]),
  (⟨771,33,19,5,4,5⟩,.modular [(3,175488243973276010165557)]),
  (⟨772,20,31,5,4,5⟩,.modular [(3,232205177213081388688761)]),
  (⟨772,21,31,5,4,5⟩,.modular [(4,28010213654851930387154134)]),
  (⟨772,32,19,5,4,5⟩,.modular [(4,28010213654851930387154134)]),
  (⟨772,33,19,5,4,5⟩,.modular [(3,232205177213081388688761)])]
private def g1 : List (RowSpec × Method) := [
  (⟨775,20,31,5,4,5⟩,.modular [(3,92866133317275825707940)]),
  (⟨775,21,31,5,4,5⟩,.modular [(4,23064675313696509215722148)]),
  (⟨775,32,19,5,4,5⟩,.modular [(4,23064675313696509215722148)]),
  (⟨775,33,19,5,4,5⟩,.modular [(3,92866133317275825707940)]),
  (⟨773,20,31,5,4,5⟩,.modular [(3,137716199348494990718517)]),
  (⟨773,21,31,5,4,5⟩,.modular [(4,3646458312063798553644008)]),
  (⟨773,32,19,5,4,5⟩,.modular [(4,3646458312063798553644008)]),
  (⟨773,33,19,5,4,5⟩,.modular [(3,137716199348494990718517)]),
  (⟨778,20,31,5,4,5⟩,.modular [(3,50457466136040107758851)]),
  (⟨778,21,31,5,4,5⟩,.modular [(4,26366005141384901796635129)]),
  (⟨778,32,19,5,4,5⟩,.modular [(4,26366005141384901796635129)]),
  (⟨778,33,19,5,4,5⟩,.modular [(3,50457466136040107758851)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1472 64 14374932040405093610378917914410865184872652479426147915847677270901238463744579646582949057806870027345887515910208 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part023 (i : Nat) (lo : 1472≤i) (hi : i<1536) : CachedGap i :=
  block_sound 1472 64 14374932040405093610378917914410865184872652479426147915847677270901238463744579646582949057806870027345887515910208 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
