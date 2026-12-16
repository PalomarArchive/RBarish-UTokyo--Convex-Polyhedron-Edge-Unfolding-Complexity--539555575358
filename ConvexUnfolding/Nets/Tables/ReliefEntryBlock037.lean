module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryRemainingAxes01
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes00

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 2368 through 2431
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨4,5,4,1,0,0⟩,.modular [(8,399145848544316225716943)]),
  (⟨4,6,4,1,0,0⟩,.distance 6 123304024153480674763289497039366368443653364821752098208803818985487970760890798649575793448828077162948773643),
  (⟨5,5,4,1,0,5⟩,.distance 10 57457473397841244223326670117585209127011217593824410410154930236014674401812309645521050630835136202036755926908916235705010818),
  (⟨5,6,4,1,0,5⟩,.lattice Bases.extraAxes8 [1,0,2,3,4,5,6,7,8,9,10,11,12] 10),
  (⟨5,5,4,1,0,0⟩,.distance 6 8537119155288848456189041582720542083710382402019346456016571369968398047442411053),
  (⟨5,6,4,1,0,0⟩,.modular [(3,2),(6,8254391850495)]),
  (⟨13,5,4,1,0,0⟩,.modular [(3,477412041717650631652141)]),
  (⟨13,6,4,1,0,0⟩,.distance 6 34202625273919986916571854279795763852280129774638987637196098321107748451593020682404528966734931920953032044),
  (⟨13,5,4,1,5,5⟩,.modular [(3,727076861281988820296350)]),
  (⟨13,6,4,1,5,5⟩,.modular [(3,727076861281988820296350)]),
  (⟨6,5,4,1,0,5⟩,.lattice Bases.extraAxes9 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨6,6,4,1,0,5⟩,.lattice Bases.extraAxes9 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4)]
private def g1 : List (RowSpec × Method) := [
  (⟨6,5,4,1,0,0⟩,.lattice Bases.residualAxes17 [4,0,3,1,2,5,6,7,8] 4),
  (⟨6,6,4,1,0,0⟩,.lattice Bases.residualAxes17 [4,0,3,1,2,5,6,7,8] 4)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 2368 64 8120950727657372516523180748132970862063817865355294214728709223124841314185439675953235949998485319698663898619968 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part037 (i : Nat) (lo : 2368≤i) (hi : i<2432) : CachedGap i :=
  block_sound 2368 64 8120950727657372516523180748132970862063817865355294214728709223124841314185439675953235949998485319698663898619968 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
