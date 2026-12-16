module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 960 through 1023
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨564,20,31,5,4,5⟩,.modular [(8,38195039493291243713017)]),
  (⟨564,21,31,5,4,5⟩,.modular [(4,11105549973087231245397032)]),
  (⟨564,32,19,5,4,5⟩,.modular [(4,11105549973087231245397032)]),
  (⟨564,33,19,5,4,5⟩,.modular [(8,38195039493291243713017)]),
  (⟨565,20,31,5,4,5⟩,.modular [(8,389723073079739761730359)]),
  (⟨565,21,31,5,4,5⟩,.modular [(4,8281689461355759739265137)]),
  (⟨565,32,19,5,4,5⟩,.modular [(6,11859410840479549794709693)]),
  (⟨565,33,19,5,4,5⟩,.modular [(8,389723073079739761730359)]),
  (⟨566,20,31,5,4,5⟩,.modular [(8,86648025346798050119138)]),
  (⟨566,21,31,5,4,5⟩,.modular [(4,20811544510475392601891645)]),
  (⟨566,32,19,5,4,5⟩,.modular [(4,20811544510475392601891645)]),
  (⟨566,33,19,5,4,5⟩,.modular [(8,86648025346798050119138)])]
private def g1 : List (RowSpec × Method) := [
  (⟨567,20,31,5,4,5⟩,.modular [(8,469920819617873243375333)]),
  (⟨567,21,31,5,4,5⟩,.modular [(6,17457562139195416948690759)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 960 64 8120950727657368072585465051293607410239809128436448051883339501990303563932689603767827727555387895593345671757888 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part015 (i : Nat) (lo : 960≤i) (hi : i<1024) : CachedGap i :=
  block_sound 960 64 8120950727657368072585465051293607410239809128436448051883339501990303563932689603767827727555387895593345671757888 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
