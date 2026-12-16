module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes00
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes01

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 3904 through 3967
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨291,5,4,1,0,5⟩,.lattice Bases.extraAxes14 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨291,6,4,1,0,5⟩,.lattice Bases.extraAxes14 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨291,5,4,1,5,5⟩,.lattice Bases.extraAxes17 [4,3,0,1,2,5,6,7,8] 4),
  (⟨291,6,4,1,5,5⟩,.lattice Bases.extraAxes17 [4,3,0,1,2,5,6,7,8] 4)]
private def g1 : List (RowSpec × Method) := [
  (⟨597,5,4,1,0,5⟩,.modular [(12,421922157072850312471)]),
  (⟨597,6,4,1,0,5⟩,.modular [(12,421922157072850312471)]),
  (⟨597,5,4,1,5,5⟩,.distance 4 3024620454651535551160890056962847292223130974219300855120858181810007532270587460067663372706245878542548789767459),
  (⟨597,6,4,1,5,5⟩,.distance 4 3024620454651535551160890056962847292223130974219300855120858181810007532270587460067663372706245878542548789767459),
  (⟨231,5,4,1,0,5⟩,.distance 4 39284100397104127101663532034393122832948609952977167683670473360963859999476896689906301411480222602845608921246914175928697552),
  (⟨231,6,4,1,0,5⟩,.distance 4 39284100397104127101663532034393122832948609952977167683670473360963859999476896689906301411480222602845608921246914175928697552)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 3904 64 5619236048521215105135068713984951768201216550523589563277255489157520842795522600142904176826872753816153966772288 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part061 (i : Nat) (lo : 3904≤i) (hi : i<3968) : CachedGap i :=
  block_sound 3904 64 5619236048521215105135068713984951768201216550523589563277255489157520842795522600142904176826872753816153966772288 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
