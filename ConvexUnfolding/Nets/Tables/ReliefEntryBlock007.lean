module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 448 through 511
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨750,20,31,5,4,5⟩,.modular [(3,78721631176379235464436)]),
  (⟨750,21,31,5,4,5⟩,.modular [(4,5403393824364485078563974)]),
  (⟨750,32,19,5,4,5⟩,.modular [(4,5403393824364485078563974)]),
  (⟨750,33,19,5,4,5⟩,.modular [(3,78721631176379235464436)]),
  (⟨751,20,31,5,4,5⟩,.modular [(3,134193312076728635456454)]),
  (⟨751,21,31,5,4,5⟩,.modular [(4,22905281311214113350745141)]),
  (⟨751,32,19,5,4,5⟩,.modular [(4,22905281311214113350745141)]),
  (⟨751,33,19,5,4,5⟩,.modular [(3,134193312076728635456454)]),
  (⟨752,20,31,5,4,5⟩,.modular [(3,50006156059952279158166)]),
  (⟨752,21,31,5,4,5⟩,.modular [(4,8312556395695517081999249)]),
  (⟨752,32,19,5,4,5⟩,.modular [(4,8312556395695517081999249)]),
  (⟨752,33,19,5,4,5⟩,.modular [(3,50006156059952279158166)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 448 64 6870093388089293810286784272719669666775406217482183662517475483807959447902833009406404306603195857611374324875328 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part007 (i : Nat) (lo : 448≤i) (hi : i<512) : CachedGap i :=
  block_sound 448 64 6870093388089293810286784272719669666775406217482183662517475483807959447902833009406404306603195857611374324875328 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
