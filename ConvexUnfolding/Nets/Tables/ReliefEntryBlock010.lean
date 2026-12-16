module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 640 through 703
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨759,20,31,5,4,5⟩,.modular [(3,145551821653174624292018)]),
  (⟨759,21,31,5,4,5⟩,.modular [(4,1568046493939486201662447)]),
  (⟨759,32,19,5,4,5⟩,.modular [(4,1568046493939486201662447)]),
  (⟨759,33,19,5,4,5⟩,.modular [(3,145551821653174624292018)]),
  (⟨760,20,31,5,4,5⟩,.modular [(3,15723868360058809401589)]),
  (⟨760,21,31,5,4,5⟩,.modular [(4,3646458312180063949232633)]),
  (⟨760,32,19,5,4,5⟩,.modular [(4,3646458312180063949232633)]),
  (⟨760,33,19,5,4,5⟩,.modular [(3,15723868360058809401589)]),
  (⟨761,20,31,5,4,5⟩,.modular [(3,86153014326766651039315)]),
  (⟨761,21,31,5,4,5⟩,.modular [(4,14698011745617939303413400)]),
  (⟨761,32,19,5,4,5⟩,.modular [(4,14698011745617939303413400)]),
  (⟨761,33,19,5,4,5⟩,.modular [(3,86153014326766651039315)])]
private def g1 : List (RowSpec × Method) := [
  (⟨762,20,31,5,4,5⟩,.modular [(3,30623092273294991471007)]),
  (⟨762,21,31,5,4,5⟩,.modular [(4,25935751284956532080672898)]),
  (⟨762,32,19,5,4,5⟩,.modular [(4,25935751284956532080672898)]),
  (⟨762,33,19,5,4,5⟩,.modular [(3,30623092273294991471007)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 640 64 9371808067207248851706721136140618753532205723604022667871188319024126664123978446931726540975570412159176529936448 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part010 (i : Nat) (lo : 640≤i) (hi : i<704) : CachedGap i :=
  block_sound 640 64 9371808067207248851706721136140618753532205723604022667871188319024126664123978446931726540975570412159176529936448 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
