module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes01
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix00
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix05
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix06
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix10

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 7488 through 7551
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨291,38,37,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,39,37,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,38,34,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,39,34,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,474,37,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,475,37,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,26,37,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4),
  (⟨291,27,37,6,5,5⟩,.lattice Bases.axes87 [5,4,0,1,2,3,6,7,8] 4)]
private def g1 : List (RowSpec × Method) := [
  (⟨291,474,25,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)]),
  (⟨291,475,25,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)]),
  (⟨291,26,25,6,4,4⟩,.modular [(8,1),(7,8587837438),(5,1342315699520893733)]),
  (⟨291,27,25,6,4,4⟩,.lattice Bases.axes14 [3,0,1,2,4,5,6,7,8] 6)]
private def g2 : List (RowSpec × Method) := [
  (⟨597,26,37,6,4,5⟩,.lattice Bases.axes170 [1,0,3,7,2,4,5,6,8,9,10,11,12] 10),
  (⟨597,27,37,6,4,5⟩,.lattice Bases.axes170 [1,0,3,7,2,4,5,6,8,9,10,11,12] 10),
  (⟨597,29,37,6,4,5⟩,.lattice Bases.axes170 [1,0,3,7,2,4,5,6,8,9,10,11,12] 10),
  (⟨597,30,37,6,4,5⟩,.lattice Bases.axes170 [1,0,3,7,2,4,5,6,8,9,10,11,12] 10),
  (⟨597,38,25,6,4,5⟩,.lattice Bases.axes170 [1,0,3,7,2,4,5,6,8,9,10,11,12] 10),
  (⟨597,39,25,6,4,5⟩,.lattice Bases.axes170 [1,0,3,7,2,4,5,6,8,9,10,11,12] 10),
  (⟨597,38,28,6,4,5⟩,.lattice Bases.axes170 [1,0,3,7,2,4,5,6,8,9,10,11,12] 10),
  (⟨597,39,28,6,4,5⟩,.lattice Bases.axes170 [1,0,3,7,2,4,5,6,8,9,10,11,12] 10)]
private def g3 : List (RowSpec × Method) := [
  (⟨597,26,37,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,27,37,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,26,473,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,27,473,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,26,25,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,27,25,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,29,25,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,30,25,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,38,25,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,39,25,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,474,25,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4),
  (⟨597,475,25,6,4,4⟩,.lattice Bases.extraAxes24 [1,0,3,6,2,4,5,7,8] 4)]
private def g4 : List (RowSpec × Method) := [
  (⟨597,35,25,6,5,5⟩,.modular [(8,1),(4,4290772988),(7,1117464072843627270)]),
  (⟨597,36,25,6,5,5⟩,.modular [(8,1),(4,4290772988),(5,1194042010223018055)]),
  (⟨597,38,37,6,5,5⟩,.lattice Bases.axes107 [1,0,3,2,4,5,6,7,8] 6),
  (⟨597,39,37,6,5,5⟩,.lattice Bases.axes107 [1,0,3,2,4,5,6,7,8] 6),
  (⟨597,38,473,6,5,5⟩,.lattice Bases.axes107 [1,0,3,2,4,5,6,7,8] 6),
  (⟨597,39,473,6,5,5⟩,.lattice Bases.axes107 [1,0,3,2,4,5,6,7,8] 6),
  (⟨597,38,25,6,5,5⟩,.lattice Bases.axes107 [1,0,3,2,4,5,6,7,8] 6),
  (⟨597,39,25,6,5,5⟩,.lattice Bases.axes107 [1,0,3,2,4,5,6,7,8] 6)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3++(g4))))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 7488 64 19379277330321112741632664554941236660026129004800658878690136210064039761062229095449772844085649433027404586819648 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p2 : rowsOK g2=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p3 : rowsOK g3=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p4 : rowsOK g4=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 (rowsOK_append _ _ p2 (rowsOK_append _ _ p3 p4))))

theorem part117 (i : Nat) (lo : 7488≤i) (hi : i<7552) : CachedGap i :=
  block_sound 7488 64 19379277330321112741632664554941236660026129004800658878690136210064039761062229095449772844085649433027404586819648 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
