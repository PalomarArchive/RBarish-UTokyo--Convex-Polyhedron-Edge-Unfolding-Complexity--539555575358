module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix01
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix02
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix11

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 13312 through 13375
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨914,26,37,6,5,5⟩,.distance 4 3136710481363082502879787184953851694611387556015783274561970196389547956119907669663821566943279567369903558878),
  (⟨914,27,37,6,5,5⟩,.distance 4 3136710481363082502879787184953851694611387556015783274561970196389547956119907669663821566943279567369903558878)]
private def g1 : List (RowSpec × Method) := [
  (⟨915,26,37,6,4,5⟩,.lattice Bases.axes21 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨915,27,37,6,4,5⟩,.lattice Bases.axes21 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨915,29,37,6,4,5⟩,.lattice Bases.axes21 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨915,30,37,6,4,5⟩,.lattice Bases.axes21 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨915,38,25,6,4,5⟩,.lattice Bases.axes21 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨915,39,25,6,4,5⟩,.lattice Bases.axes21 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨915,38,28,6,4,5⟩,.lattice Bases.axes21 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨915,39,28,6,4,5⟩,.lattice Bases.axes21 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def g2 : List (RowSpec × Method) := [
  (⟨915,38,37,6,5,5⟩,.distance 6 1976068742000135533002307147072161689875197272271955386858778527702832154820280403765160055859474998727216102586),
  (⟨915,39,37,6,5,5⟩,.distance 6 1976068742000135533002307147072161689875197272271955386858778527702832154820280403765160055859474998727216102586),
  (⟨915,38,473,6,5,5⟩,.distance 6 1976068742000135533002307147072161689875197272271955386858778527702832154820280403765160055859474998727216102586),
  (⟨915,39,473,6,5,5⟩,.distance 6 1976068742000135533002307147072161689875197272271955386858778527702832154820280403765160055859474998727216102586),
  (⟨915,38,25,6,5,5⟩,.distance 6 1976068742000135533002307147072161689875197272271955386858778527702832154820280403765160055859474998727216102586),
  (⟨915,39,25,6,5,5⟩,.distance 6 1976068742000135533002307147072161689875197272271955386858778527702832154820280403765160055859474998727216102586),
  (⟨915,474,37,6,5,5⟩,.distance 6 1976068742000135533002307147072161689875197272271955386858778527702832154820280403765160055859474998727216102586),
  (⟨915,475,37,6,5,5⟩,.distance 6 1976068742000135533002307147072161689875197272271955386858778527702832154820280403765160055859474998727216102586),
  (⟨915,26,37,6,5,5⟩,.distance 6 1976068742000135533002307147072161689875197272271955386858778527702832154820280403765160055859474998727216102586),
  (⟨915,27,37,6,5,5⟩,.distance 6 1976068742000135533002307147072161689875197272271955386858778527702832154820280403765160055859474998727216102586)]
private def g3 : List (RowSpec × Method) := [
  (⟨916,26,37,6,4,5⟩,.lattice Bases.axes32 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨916,27,37,6,4,5⟩,.lattice Bases.axes32 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨916,29,37,6,4,5⟩,.lattice Bases.axes32 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨916,30,37,6,4,5⟩,.lattice Bases.axes32 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨916,38,25,6,4,5⟩,.lattice Bases.axes32 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨916,39,25,6,4,5⟩,.lattice Bases.axes32 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨916,38,28,6,4,5⟩,.lattice Bases.axes32 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨916,39,28,6,4,5⟩,.lattice Bases.axes32 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4)]
private def g4 : List (RowSpec × Method) := [
  (⟨917,26,37,6,4,5⟩,.lattice Bases.axes184 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨917,27,37,6,4,5⟩,.lattice Bases.axes184 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨917,29,37,6,4,5⟩,.lattice Bases.axes184 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨917,30,37,6,4,5⟩,.lattice Bases.axes184 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨917,38,25,6,4,5⟩,.lattice Bases.axes184 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨917,39,25,6,4,5⟩,.lattice Bases.axes184 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3++(g4))))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 13312 64 20629523974242542714779267583840723187663840711614932851818362639440509844342495917155856724419199284053694124130368 rows=true := by decide +kernel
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

theorem part208 (i : Nat) (lo : 13312≤i) (hi : i<13376) : CachedGap i :=
  block_sound 13312 64 20629523974242542714779267583840723187663840711614932851818362639440509844342495917155856724419199284053694124130368 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
