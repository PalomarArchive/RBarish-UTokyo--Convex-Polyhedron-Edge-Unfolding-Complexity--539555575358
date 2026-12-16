module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes01
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix01

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 7360 through 7423
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨348,29,37,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,30,37,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,29,34,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,30,34,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,26,34,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,27,34,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,38,28,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,39,28,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,35,25,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,36,25,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,35,28,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4),
  (⟨348,36,28,6,4,5⟩,.lattice Bases.axes30 [7,4,0,1,2,3,5,6,8,9,10,11,12] 4)]
private def g1 : List (RowSpec × Method) := [
  (⟨348,29,37,6,4,4⟩,.modular []),
  (⟨348,30,37,6,4,4⟩,.modular [(3,1)]),
  (⟨348,29,473,6,4,4⟩,.modular []),
  (⟨348,30,473,6,4,4⟩,.modular [(3,1)]),
  (⟨348,29,25,6,4,4⟩,.modular []),
  (⟨348,30,25,6,4,4⟩,.modular [(3,1)]),
  (⟨348,26,25,6,4,4⟩,.modular []),
  (⟨348,27,25,6,4,4⟩,.modular [(3,1)]),
  (⟨348,38,28,6,4,4⟩,.modular []),
  (⟨348,39,28,6,4,4⟩,.modular [(3,1),(6,80421498014116)]),
  (⟨348,474,28,6,4,4⟩,.modular []),
  (⟨348,475,28,6,4,4⟩,.modular [(3,1)])]
private def g2 : List (RowSpec × Method) := [
  (⟨348,38,25,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,39,25,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,35,25,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,36,25,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,35,37,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,36,37,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,35,473,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,36,473,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,38,34,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,39,34,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,474,34,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,475,34,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,26,37,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,27,37,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,26,34,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4),
  (⟨348,27,34,6,5,5⟩,.lattice Bases.extraAxes26 [4,3,0,1,2,5,6,7,8] 4)]
private def g3 : List (RowSpec × Method) := [
  (⟨348,38,25,6,6,6⟩,.modular []),
  (⟨348,39,25,6,6,6⟩,.modular []),
  (⟨348,474,25,6,6,6⟩,.modular []),
  (⟨348,475,25,6,6,6⟩,.modular []),
  (⟨348,26,37,6,6,6⟩,.modular []),
  (⟨348,27,37,6,6,6⟩,.modular []),
  (⟨348,26,473,6,6,6⟩,.modular []),
  (⟨348,27,473,6,6,6⟩,.modular []),
  (⟨348,26,25,6,6,6⟩,.modular []),
  (⟨348,27,25,6,6,6⟩,.modular [])]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3)))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 7360 64 30636077380160408794624829867920507805467999897377200831081318580865252287231303930607062701196814674904837637546048 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p2 : rowsOK g2=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p3 : rowsOK g3=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 (rowsOK_append _ _ p2 p3)))

theorem part115 (i : Nat) (lo : 7360≤i) (hi : i<7424) : CachedGap i :=
  block_sound 7360 64 30636077380160408794624829867920507805467999897377200831081318580865252287231303930607062701196814674904837637546048 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
