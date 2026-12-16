module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefResidueDistance
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes00
public import ConvexUnfolding.Nets.Tables.ReliefEntryPruned
public import ConvexUnfolding.Nets.Tables.ReliefEntryKey

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact modular checks for representative contacts 26112 through 26175
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨231,8,7,2,1,1⟩,.lattice Bases.extraAxes4 [0,3,4,1,2,5,6,7,8] 4),
  (⟨231,9,7,2,1,1⟩,.modular []),
  (⟨231,8,7,2,1,2⟩,.lattice Bases.extraAxes7 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨231,9,7,2,1,2⟩,.lattice Bases.extraAxes7 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨1123,8,7,2,1,1⟩,.modular [(3,801798028086400612878193)]),
  (⟨1123,9,7,2,1,1⟩,.modular [(3,801798028086400612878193)])]
private def g1 : List (RowSpec × Method) := [
  (⟨1123,8,7,2,2,2⟩,.modular [(3,133452818665516927897743)]),
  (⟨1123,9,7,2,2,2⟩,.modular [(3,133452818665516927897743)]),
  (⟨1123,8,7,2,6,6⟩,.distance 4 506616846282067885768928570474197190407105901294976019523955536209),
  (⟨1123,9,7,2,6,6⟩,.distance 4 506616846282067885768928570474197190407105901294976019523955536209),
  (⟨1124,8,7,2,1,1⟩,.modular [(3,1549791948081804667762147)]),
  (⟨1124,9,7,2,1,1⟩,.modular [(4,61)]),
  (⟨1124,8,7,2,6,6⟩,.distance 4 916722100444832012976050457511351235353634742204099254439406263574),
  (⟨1124,9,7,2,6,6⟩,.distance 4 916722100444832012976050457511351235353634742204099254439406263574),
  (⟨1125,8,7,2,1,1⟩,.modular [(3,1418658098427377797686214)]),
  (⟨1125,9,7,2,1,1⟩,.modular [(3,1418658098427377797686214)]),
  (⟨1125,8,7,2,2,2⟩,.modular [(3,815645965424653899337066)]),
  (⟨1125,9,7,2,2,2⟩,.modular [(3,815645965424653899337066)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 26112 64 10622665332236618092158451139328779614996164711663975266266988134702757757469417771506181201822705856808263572783168 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part408 (i : Nat) (lo : 26112≤i) (hi : i<26176) : CachedGap i :=
  block_sound 26112 64 10622665332236618092158451139328779614996164711663975266266988134702757757469417771506181201822705856808263572783168 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
