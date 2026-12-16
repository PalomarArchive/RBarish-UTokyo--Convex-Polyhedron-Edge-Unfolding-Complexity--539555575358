module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 320 through 383
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨743,32,19,5,4,5⟩,.modular [(4,6578623959481398810869666)]),
  (⟨743,33,19,5,4,5⟩,.modular [(3,216698397884068854638122)]),
  (⟨744,20,31,5,4,5⟩,.modular [(3,245211675774268396394582)]),
  (⟨744,21,31,5,4,5⟩,.modular [(4,24014474595695943888145267)]),
  (⟨744,32,19,5,4,5⟩,.modular [(4,24014474595695943888145267)]),
  (⟨744,33,19,5,4,5⟩,.modular [(3,245211675774268396394582)]),
  (⟨745,20,31,5,4,5⟩,.modular [(3,71490728506513521622465)]),
  (⟨745,21,31,5,4,5⟩,.modular [(4,8680356028210656924676487)]),
  (⟨745,32,19,5,4,5⟩,.modular [(4,8680356028210656924676487)]),
  (⟨745,33,19,5,4,5⟩,.modular [(3,71490728506513521622465)]),
  (⟨746,20,31,5,4,5⟩,.modular [(3,231198712953167688565421)]),
  (⟨746,21,31,5,4,5⟩,.modular [(4,24935670073495074734955358)]),
  (⟨746,32,19,5,4,5⟩,.modular [(4,24935670073495074734955358)]),
  (⟨746,33,19,5,4,5⟩,.modular [(3,231198712953167688565421)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 320 64 8120645342564704528558320696905587214792110055518679997553623339100148628022226178557545099849642670376563339690048 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part005 (i : Nat) (lo : 320≤i) (hi : i<384) : CachedGap i :=
  block_sound 320 64 8120645342564704528558320696905587214792110055518679997553623339100148628022226178557545099849642670376563339690048 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
