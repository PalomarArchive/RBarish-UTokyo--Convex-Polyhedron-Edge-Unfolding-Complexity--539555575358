module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryRemainingAxes01
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes00

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 2432 through 2495
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨6,5,4,1,0,5⟩,.lattice Bases.extraAxes9 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨6,6,4,1,0,5⟩,.lattice Bases.extraAxes9 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨6,5,4,1,0,0⟩,.lattice Bases.residualAxes17 [4,0,3,1,2,5,6,7,8] 4),
  (⟨6,6,4,1,0,0⟩,.lattice Bases.residualAxes17 [4,0,3,1,2,5,6,7,8] 4)]
private def g1 : List (RowSpec × Method) := [
  (⟨7,5,4,1,0,5⟩,.distance 10 53598593765266111434902301711228004281263331247681214803925545227800664570560661050429207042647),
  (⟨7,6,4,1,0,5⟩,.distance 10 53598593765266111434902301711228004281263331247681214803925545227800664570560661050429207042647),
  (⟨7,5,4,1,0,0⟩,.modular [(8,5322879933134477175578153)]),
  (⟨7,6,4,1,0,0⟩,.distance 6 48541266835650237980909224375791468160748212279959469428099360822513769184450561985042018666277736667414353380),
  (⟨7,5,4,1,5,5⟩,.modular [(3,1904069994812117982404579)]),
  (⟨7,6,4,1,5,5⟩,.modular [(3,1904069994812117982404579)]),
  (⟨8,5,4,1,0,5⟩,.distance 4 3416900069078525829936293007628491179498392472179032239743357493425180741676407211156806045300008),
  (⟨8,6,4,1,0,5⟩,.distance 4 3416900069078525829936293007628491179498392472179032239743357493425180741676407211156806045300008)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 2432 64 6870093388052889071435644541965772543626862589350565864518169775776528266849962391379482966154548963462976352026688 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part038 (i : Nat) (lo : 2432≤i) (hi : i<2496) : CachedGap i :=
  block_sound 2432 64 6870093388052889071435644541965772543626862589350565864518169775776528266849962391379482966154548963462976352026688 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
