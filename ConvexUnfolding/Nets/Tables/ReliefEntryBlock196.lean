module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix00
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix02
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix09

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 12544 through 12607
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨859,26,34,6,4,5⟩,.lattice Bases.axes145 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨859,27,34,6,4,5⟩,.lattice Bases.axes145 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨859,29,34,6,4,5⟩,.lattice Bases.axes145 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨859,30,34,6,4,5⟩,.lattice Bases.axes145 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨859,35,25,6,4,5⟩,.lattice Bases.axes145 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨859,36,25,6,4,5⟩,.lattice Bases.axes145 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨859,35,28,6,4,5⟩,.lattice Bases.axes145 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨859,36,28,6,4,5⟩,.lattice Bases.axes145 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4)]
private def g1 : List (RowSpec × Method) := [
  (⟨860,26,34,6,4,5⟩,.lattice Bases.axes156 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨860,27,34,6,4,5⟩,.lattice Bases.axes156 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨860,29,34,6,4,5⟩,.lattice Bases.axes156 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨860,30,34,6,4,5⟩,.lattice Bases.axes156 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨860,35,25,6,4,5⟩,.lattice Bases.axes156 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨860,36,25,6,4,5⟩,.lattice Bases.axes156 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨860,35,28,6,4,5⟩,.lattice Bases.axes156 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨860,36,28,6,4,5⟩,.lattice Bases.axes156 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4)]
private def g2 : List (RowSpec × Method) := [
  (⟨860,35,37,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,36,37,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,35,473,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,36,473,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,35,25,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,36,25,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,38,34,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,39,34,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,474,34,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,475,34,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,26,34,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788),
  (⟨860,27,34,6,5,5⟩,.distance 4 1235995339767333915578510856056815478638933625466325165047131068837683709126527472647730290313896560503677502788)]
private def g3 : List (RowSpec × Method) := [
  (⟨861,26,34,6,4,5⟩,.lattice Bases.axes45 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨861,27,34,6,4,5⟩,.lattice Bases.axes45 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨861,29,34,6,4,5⟩,.lattice Bases.axes45 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨861,30,34,6,4,5⟩,.lattice Bases.axes45 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨861,35,25,6,4,5⟩,.lattice Bases.axes45 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨861,36,25,6,4,5⟩,.lattice Bases.axes45 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨861,35,28,6,4,5⟩,.lattice Bases.axes45 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨861,36,28,6,4,5⟩,.lattice Bases.axes45 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4)]
private def g4 : List (RowSpec × Method) := [
  (⟨862,26,34,6,4,5⟩,.lattice Bases.axes11 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4),
  (⟨862,27,34,6,4,5⟩,.lattice Bases.axes11 [3,0,1,2,4,5,6,7,8,9,10,11,12] 4)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3++(g4))))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 12544 64 23131238653378700125082698701310158985752341644125974619040937962610519013165282594927641860205937260067082847125568 rows=true := by decide +kernel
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

theorem part196 (i : Nat) (lo : 12544≤i) (hi : i<12608) : CachedGap i :=
  block_sound 12544 64 23131238653378700125082698701310158985752341644125974619040937962610519013165282594927641860205937260067082847125568 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
