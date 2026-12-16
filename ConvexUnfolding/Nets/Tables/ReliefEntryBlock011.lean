module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 704 through 767
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨763,20,31,5,4,5⟩,.modular [(3,104385779719698582618695)]),
  (⟨763,21,31,5,4,5⟩,.modular [(4,23426818802468651412427903)]),
  (⟨763,32,19,5,4,5⟩,.modular [(4,23426818802468651412427903)]),
  (⟨763,33,19,5,4,5⟩,.modular [(3,104385779719698582618695)]),
  (⟨764,20,31,5,4,5⟩,.modular [(3,5190383740956849820953)]),
  (⟨764,21,31,5,4,5⟩,.modular [(4,12178123080781164119775717)]),
  (⟨764,32,19,5,4,5⟩,.modular [(4,12178123080781164119775717)]),
  (⟨764,33,19,5,4,5⟩,.modular [(3,5190383740956849820953)]),
  (⟨765,20,31,5,4,5⟩,.modular [(3,29875583514674002543541)]),
  (⟨765,21,31,5,4,5⟩,.modular [(4,19334945704053911243534914)]),
  (⟨765,32,19,5,4,5⟩,.modular [(4,19334945704053911243534914)]),
  (⟨765,33,19,5,4,5⟩,.modular [(3,29875583514674002543541)])]
private def g1 : List (RowSpec × Method) := [
  (⟨766,20,31,5,4,5⟩,.modular [(3,171686471003601757326113)]),
  (⟨766,21,31,5,4,5⟩,.modular [(4,17147995070476072799620095)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 704 64 8120950727657372516523180748132970862063817865341600272748419054521611678548541896599075674326869671341776510910528 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part011 (i : Nat) (lo : 704≤i) (hi : i<768) : CachedGap i :=
  block_sound 704 64 8120950727657372516523180748132970862063817865341600272748419054521611678548541896599075674326869671341776510910528 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
