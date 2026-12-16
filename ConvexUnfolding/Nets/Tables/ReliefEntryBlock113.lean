module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix04
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix06

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 7232 through 7295
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨146,5,4,1,0,5⟩,.distance 4 7014333304790869363860831326826429691181819401674927207947920797261025555914145128473963439838515),
  (⟨146,6,4,1,0,5⟩,.distance 4 7014333304790869363860831326826429691181819401674927207947920797261025555914145128473963439838515),
  (⟨146,5,4,1,0,0⟩,.modular [(3,2400575765565904531512215)]),
  (⟨146,6,4,1,0,0⟩,.distance 4 28439539439582443817566050450951542788547487129262931836394468655867677739223009178465734316201195698539867270),
  (⟨953,5,4,1,0,5⟩,.distance 4 3854926672292928727616902198751628706177403588567100335265255519831057228432697595745241963705771),
  (⟨953,6,4,1,0,5⟩,.distance 4 3854926672292928727616902198751628706177403588567100335265255519831057228432697595745241963705771),
  (⟨953,5,4,1,5,5⟩,.modular [(3,1373085286116819178385997)]),
  (⟨953,6,4,1,5,5⟩,.modular [(3,1373085286116819178385997)])]
private def g1 : List (RowSpec × Method) := [
  (⟨286,26,34,6,4,5⟩,.lattice Bases.axes97 [7,5,0,1,2,3,4,6,8,9,10,11,12] 4),
  (⟨286,27,34,6,4,5⟩,.lattice Bases.axes97 [7,5,0,1,2,3,4,6,8,9,10,11,12] 4),
  (⟨286,26,37,6,4,5⟩,.lattice Bases.axes97 [7,5,0,1,2,3,4,6,8,9,10,11,12] 4),
  (⟨286,27,37,6,4,5⟩,.lattice Bases.axes97 [7,5,0,1,2,3,4,6,8,9,10,11,12] 4),
  (⟨286,38,25,6,4,5⟩,.lattice Bases.axes97 [7,5,0,1,2,3,4,6,8,9,10,11,12] 4),
  (⟨286,39,25,6,4,5⟩,.lattice Bases.axes97 [7,5,0,1,2,3,4,6,8,9,10,11,12] 4)]
private def g2 : List (RowSpec × Method) := [
  (⟨286,26,37,6,4,4⟩,.lattice Bases.axes77 [4,3,0,1,2,5,6,7,8] 4),
  (⟨286,27,37,6,4,4⟩,.lattice Bases.axes77 [4,3,0,1,2,5,6,7,8] 4),
  (⟨286,29,473,6,4,4⟩,.lattice Bases.axes77 [4,3,0,1,2,5,6,7,8] 4),
  (⟨286,30,473,6,4,4⟩,.lattice Bases.axes77 [4,3,0,1,2,5,6,7,8] 4),
  (⟨286,26,473,6,4,4⟩,.lattice Bases.axes77 [4,3,0,1,2,5,6,7,8] 4),
  (⟨286,27,473,6,4,4⟩,.lattice Bases.axes77 [4,3,0,1,2,5,6,7,8] 4),
  (⟨286,26,25,6,4,4⟩,.lattice Bases.axes77 [4,3,0,1,2,5,6,7,8] 4),
  (⟨286,27,25,6,4,4⟩,.lattice Bases.axes77 [4,3,0,1,2,5,6,7,8] 4)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 7232 64 8122172268009837653392049298054181465127344025002567500707240416086104952397089960696269325161405661258783769493568 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p2 : rowsOK g2=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 p2))

theorem part113 (i : Nat) (lo : 7232≤i) (hi : i<7296) : CachedGap i :=
  block_sound 7232 64 8122172268009837653392049298054181465127344025002567500707240416086104952397089960696269325161405661258783769493568 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
