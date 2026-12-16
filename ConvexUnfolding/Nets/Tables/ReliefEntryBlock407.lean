module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes00

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 26048 through 26111
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨1107,8,7,2,2,2⟩,.modular [(3,567593932590182150391895)]),
  (⟨1107,9,7,2,2,2⟩,.modular [(3,567593932590182150391895)]),
  (⟨1107,8,7,2,6,6⟩,.distance 4 79741815932092727992437382652532434220530612784348330707848147471),
  (⟨1107,9,7,2,6,6⟩,.distance 4 79741815932092727992437382652532434220530612784348330707848147471),
  (⟨1112,8,7,2,1,1⟩,.modular [(8,428844632532943010906592)]),
  (⟨1112,9,7,2,1,1⟩,.modular [(6,75)]),
  (⟨1112,8,7,2,2,2⟩,.modular [(8,37127243954609685640286)]),
  (⟨1112,9,7,2,2,2⟩,.modular [(8,37127243954609685640286)]),
  (⟨1121,8,7,2,1,1⟩,.modular [(3,1714480653611559040889209)]),
  (⟨1121,9,7,2,1,1⟩,.modular [(4,40)]),
  (⟨1121,8,7,2,2,2⟩,.modular [(3,1490255088981477388389741)]),
  (⟨1121,9,7,2,2,2⟩,.modular [(3,1490255088981477388389741)]),
  (⟨1121,8,7,2,6,6⟩,.distance 4 1331171730523187086507495956048141745642143391577687433983527623983),
  (⟨1121,9,7,2,6,6⟩,.distance 4 1331171730523187086507495956048141745642143391577687433983527623983)]
private def g1 : List (RowSpec × Method) := [
  (⟨1122,8,7,2,1,1⟩,.modular [(8,858122402449249441668524)]),
  (⟨1122,9,7,2,1,1⟩,.modular [(4,52)]),
  (⟨1122,8,7,2,2,2⟩,.modular [(8,1606792868161885866561825)]),
  (⟨1122,9,7,2,2,2⟩,.modular [(8,1606792868161885866561825)]),
  (⟨231,8,7,2,1,2⟩,.lattice Bases.extraAxes7 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨231,9,7,2,1,2⟩,.lattice Bases.extraAxes7 [4,0,3,1,2,5,6,7,8,9,10,11,12] 4)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 26048 64 11873522671786503315217687671024280682403417414499521050676050246474593747979262436516153730612619305045886259953728 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part407 (i : Nat) (lo : 26048≤i) (hi : i<26112) : CachedGap i :=
  block_sound 26048 64 11873522671786503315217687671024280682403417414499521050676050246474593747979262436516153730612619305045886259953728 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
