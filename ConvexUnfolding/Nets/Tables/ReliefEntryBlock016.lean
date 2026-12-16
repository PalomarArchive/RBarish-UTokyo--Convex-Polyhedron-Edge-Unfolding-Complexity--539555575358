module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1024 through 1087
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨567,20,31,5,4,5⟩,.modular [(8,469920819617873243375333)]),
  (⟨567,21,31,5,4,5⟩,.modular [(6,17457562139195416948690759)]),
  (⟨567,32,19,5,4,5⟩,.modular [(6,17457562139195416948690759)]),
  (⟨567,33,19,5,4,5⟩,.modular [(8,469920819617873243375333)]),
  (⟨568,20,31,5,4,5⟩,.modular [(8,394218176792195659315581)]),
  (⟨568,21,31,5,4,5⟩,.modular [(4,605072266179208799913793)]),
  (⟨568,32,19,5,4,5⟩,.modular [(6,7601011624466335853415550)]),
  (⟨568,33,19,5,4,5⟩,.modular [(8,394218176792195659315581)]),
  (⟨569,20,31,5,4,5⟩,.modular [(8,95097566231109675083029)]),
  (⟨569,21,31,5,4,5⟩,.modular [(4,8281689461391438766454831)]),
  (⟨569,32,19,5,4,5⟩,.modular [(6,4837727997397057508635201)]),
  (⟨569,33,19,5,4,5⟩,.modular [(8,95097566231109675083029)])]
private def g1 : List (RowSpec × Method) := [
  (⟨570,20,31,5,4,5⟩,.modular [(8,296859310369154989940377)]),
  (⟨570,21,31,5,4,5⟩,.modular [(4,24551283980676820330839273)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1024 64 8120950727657372516523180748132974716565588154486582256623980488746231029630871728926309504625147177304318594515008 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part016 (i : Nat) (lo : 1024≤i) (hi : i<1088) : CachedGap i :=
  block_sound 1024 64 8120950727657372516523180748132974716565588154486582256623980488746231029630871728926309504625147177304318594515008 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
