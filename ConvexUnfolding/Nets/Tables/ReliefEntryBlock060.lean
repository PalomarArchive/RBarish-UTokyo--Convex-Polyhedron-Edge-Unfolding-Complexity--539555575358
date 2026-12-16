module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes00

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 3840 through 3903
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨1102,5,4,1,5,5⟩,.distance 4 2585503065724399208783696466963940218248045988655877369829052538202450567996195690806565602590361359938197821215804400),
  (⟨1102,6,4,1,5,5⟩,.distance 4 2585503065724399208783696466963940218248045988655877369829052538202450567996195690806565602590361359938197821215804400),
  (⟨1102,5,4,1,6,6⟩,.distance 4 122654098591918427278446450499565988551311269),
  (⟨1102,6,4,1,6,6⟩,.distance 4 122654098591918427278446450499565988551311269),
  (⟨1102,5,4,1,0,0⟩,.distance 4 83474053962824296016070628808823078156472176659409535501984254799541343141187003874),
  (⟨1102,6,4,1,0,0⟩,.distance 4 83474053962824296016070628808823078156472176659409535501984254799541343141187003874),
  (⟨178,5,4,1,0,5⟩,.modular [(3,1411936678429279262593944)]),
  (⟨178,6,4,1,0,5⟩,.modular [(3,1411936678429279262593944)]),
  (⟨178,5,4,1,5,5⟩,.modular [(3,38076688806990682792684)]),
  (⟨178,6,4,1,5,5⟩,.modular [(3,38076688806990682792684)]),
  (⟨291,5,4,1,0,5⟩,.lattice Bases.extraAxes14 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨291,6,4,1,0,5⟩,.lattice Bases.extraAxes14 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4)]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 3840 64 6870093388071091441403554898015919066600409084935625730080414027205845542389650614663753004877125281323137504641088 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part060 (i : Nat) (lo : 3840≤i) (hi : i<3904) : CachedGap i :=
  block_sound 3840 64 6870093388071091441403554898015919066600409084935625730080414027205845542389650614663753004877125281323137504641088 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
