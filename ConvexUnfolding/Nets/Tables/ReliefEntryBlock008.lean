module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 512 through 575
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨752,32,19,5,4,5⟩,.modular [(4,8312556395695517081999249)]),
  (⟨752,33,19,5,4,5⟩,.modular [(3,50006156059952279158166)]),
  (⟨753,20,31,5,4,5⟩,.modular [(3,70970437623952227353807)]),
  (⟨753,21,31,5,4,5⟩,.modular [(4,5403393824012476509769481)]),
  (⟨753,32,19,5,4,5⟩,.modular [(4,5403393824012476509769481)]),
  (⟨753,33,19,5,4,5⟩,.modular [(3,70970437623952227353807)]),
  (⟨754,20,31,5,4,5⟩,.modular [(3,34749895155361649514173)]),
  (⟨754,21,31,5,4,5⟩,.modular [(4,20603717713355545194487095)]),
  (⟨754,32,19,5,4,5⟩,.modular [(4,20603717713355545194487095)]),
  (⟨754,33,19,5,4,5⟩,.modular [(3,34749895155361649514173)]),
  (⟨755,20,31,5,4,5⟩,.modular [(3,105367991815369027505834)]),
  (⟨755,21,31,5,4,5⟩,.modular [(4,17492807044843245042199043)]),
  (⟨755,32,19,5,4,5⟩,.modular [(4,17492807044843245042199043)]),
  (⟨755,33,19,5,4,5⟩,.modular [(3,105367991815369027505834)])]
private def g1 : List (RowSpec × Method) := [
  (⟨756,20,31,5,4,5⟩,.modular [(3,50585723870156121699080)]),
  (⟨756,21,31,5,4,5⟩,.modular [(4,24551283980639264402183282)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 512 64 9371807992668543830944716092094568320248824138850214208712225543105820337015604984820710459808801374595344813523008 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part008 (i : Nat) (lo : 512≤i) (hi : i<576) : CachedGap i :=
  block_sound 512 64 9371807992668543830944716092094568320248824138850214208712225543105820337015604984820710459808801374595344813523008 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
