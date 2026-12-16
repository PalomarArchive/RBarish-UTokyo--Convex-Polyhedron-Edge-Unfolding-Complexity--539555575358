module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 384 through 447
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨746,32,19,5,4,5⟩,.modular [(4,24935670073495074734955358)]),
  (⟨746,33,19,5,4,5⟩,.modular [(3,231198712953167688565421)]),
  (⟨747,20,31,5,4,5⟩,.modular [(3,9901158009062714058987)]),
  (⟨747,21,31,5,4,5⟩,.modular [(4,17492807044533213085509556)]),
  (⟨747,32,19,5,4,5⟩,.modular [(4,17492807044533213085509556)]),
  (⟨747,33,19,5,4,5⟩,.modular [(3,9901158009062714058987)]),
  (⟨748,20,31,5,4,5⟩,.modular [(3,16018202105993336674924)]),
  (⟨748,21,31,5,4,5⟩,.modular [(4,26637537258865838419888281)]),
  (⟨748,32,19,5,4,5⟩,.modular [(4,26637537258865838419888281)]),
  (⟨748,33,19,5,4,5⟩,.modular [(3,16018202105993336674924)]),
  (⟨749,20,31,5,4,5⟩,.modular [(3,130234051948991115708562)]),
  (⟨749,21,31,5,4,5⟩,.modular [(4,8312556395506709395839007)]),
  (⟨749,32,19,5,4,5⟩,.modular [(4,8312556395506709395839007)]),
  (⟨749,33,19,5,4,5⟩,.modular [(3,130234051948991115708562)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 384 64 8120950727639170146555005577405904709460016091985520808510261411477106448314709236347242749971027611234637499859008 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part006 (i : Nat) (lo : 384≤i) (hi : i<448) : CachedGap i :=
  block_sound 384 64 8120950727639170146555005577405904709460016091985520808510261411477106448314709236347242749971027611234637499859008 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
