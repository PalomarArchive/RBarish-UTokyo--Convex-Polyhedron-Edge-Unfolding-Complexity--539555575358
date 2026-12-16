module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryRemainingAxes00
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix00
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix01
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix04

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 11136 through 11199
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨810,26,34,6,5,5⟩,.distance 4 1713709932517367516189245465180446024631795233639860775952928380834200116575994166650981798920705817941263385000),
  (⟨810,27,34,6,5,5⟩,.distance 4 1713709932517367516189245465180446024631795233639860775952928380834200116575994166650981798920705817941263385000)]
private def g1 : List (RowSpec × Method) := [
  (⟨626,26,37,6,4,5⟩,.lattice Bases.axes10 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨626,27,37,6,4,5⟩,.lattice Bases.axes10 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨626,26,34,6,4,5⟩,.lattice Bases.axes10 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨626,27,34,6,4,5⟩,.lattice Bases.axes10 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨626,38,25,6,4,5⟩,.lattice Bases.axes10 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨626,39,25,6,4,5⟩,.lattice Bases.axes10 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨626,35,25,6,4,5⟩,.lattice Bases.axes10 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨626,36,25,6,4,5⟩,.lattice Bases.axes10 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def g2 : List (RowSpec × Method) := [
  (⟨627,26,37,6,4,5⟩,.lattice Bases.axes22 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨627,27,37,6,4,5⟩,.lattice Bases.axes22 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨627,26,34,6,4,5⟩,.lattice Bases.axes22 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨627,27,34,6,4,5⟩,.lattice Bases.axes22 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨627,38,25,6,4,5⟩,.lattice Bases.axes22 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨627,39,25,6,4,5⟩,.lattice Bases.axes22 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨627,35,25,6,4,5⟩,.lattice Bases.axes22 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10),
  (⟨627,36,25,6,4,5⟩,.lattice Bases.axes22 [3,0,1,2,4,5,6,7,8,9,10,11,12] 10)]
private def g3 : List (RowSpec × Method) := [
  (⟨627,26,37,6,4,4⟩,.distance 6 999966211034298715995461381665142095733439788415625556911258314246181695681104984310616754144739001963758),
  (⟨627,27,37,6,4,4⟩,.lattice Bases.residualAxes15 [3,0,1,2,4,5,6,7,8] 6),
  (⟨627,26,473,6,4,4⟩,.distance 6 999966211034298715995461381665142095733439788415625556911258314246181695681104984310616754144739001963758),
  (⟨627,27,473,6,4,4⟩,.lattice Bases.residualAxes15 [3,0,1,2,4,5,6,7,8] 6),
  (⟨627,26,25,6,4,4⟩,.distance 6 999966211034298715995461381665142095733439788415625556911258314246181695681104984310616754144739001963758),
  (⟨627,27,25,6,4,4⟩,.lattice Bases.residualAxes15 [3,0,1,2,4,5,6,7,8] 6),
  (⟨627,38,25,6,4,4⟩,.distance 6 999966211034298715995461381665142095733439788415625556911258314246181695681104984310616754144739001963758),
  (⟨627,39,25,6,4,4⟩,.lattice Bases.residualAxes15 [3,0,1,2,4,5,6,7,8] 6),
  (⟨627,474,25,6,4,4⟩,.distance 6 999966211034298715995461381665142095733439788415625556911258314246181695681104984310616754144739001963758),
  (⟨627,475,25,6,4,4⟩,.lattice Bases.residualAxes15 [3,0,1,2,4,5,6,7,8] 6)]
private def g4 : List (RowSpec × Method) := [
  (⟨811,26,34,6,4,5⟩,.lattice Bases.axes70 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨811,27,34,6,4,5⟩,.lattice Bases.axes70 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨811,29,34,6,4,5⟩,.lattice Bases.axes70 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨811,30,34,6,4,5⟩,.lattice Bases.axes70 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨811,35,25,6,4,5⟩,.lattice Bases.axes70 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨811,36,25,6,4,5⟩,.lattice Bases.axes70 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3++(g4))))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 11136 64 20629523974242542714779002639875542420794892579202759564389847155812593854600156573385750128595791846411291003715648 rows=true := by decide +kernel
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

theorem part174 (i : Nat) (lo : 11136≤i) (hi : i<11200) : CachedGap i :=
  block_sound 11136 64 20629523974242542714779002639875542420794892579202759564389847155812593854600156573385750128595791846411291003715648 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
