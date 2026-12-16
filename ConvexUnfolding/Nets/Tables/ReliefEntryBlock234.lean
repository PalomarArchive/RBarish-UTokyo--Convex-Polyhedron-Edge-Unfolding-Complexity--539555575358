module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 14976 through 15039
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨3,41,40,7,6,6⟩,.distance 4 1),
  (⟨3,0,40,7,6,6⟩,.modular []),
  (⟨4,0,40,7,6,6⟩,.modular []),
  (⟨5,41,40,7,6,6⟩,.distance 4 1),
  (⟨5,0,40,7,6,6⟩,.modular []),
  (⟨954,41,40,7,6,6⟩,.distance 4 1),
  (⟨954,0,40,7,6,6⟩,.modular []),
  (⟨955,41,40,7,6,6⟩,.distance 4 1),
  (⟨955,0,40,7,6,6⟩,.modular [])]
private def g1 : List (RowSpec × Method) := [
  (⟨956,41,40,7,6,6⟩,.distance 4 1),
  (⟨956,0,40,7,6,6⟩,.modular []),
  (⟨13,41,40,7,6,6⟩,.distance 4 1),
  (⟨13,0,40,7,6,6⟩,.modular []),
  (⟨957,0,40,7,6,6⟩,.modular []),
  (⟨958,41,40,7,6,6⟩,.distance 4 1),
  (⟨958,0,40,7,6,6⟩,.modular []),
  (⟨959,41,40,7,6,6⟩,.distance 4 1),
  (⟨959,0,40,7,6,6⟩,.modular [])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 14976 64 10016480696079484296145677237133092027939926720578958896937390468879996502275754576674107647874360081656396820774976 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part234 (i : Nat) (lo : 14976≤i) (hi : i<15040) : CachedGap i :=
  block_sound 14976 64 10016480696079484296145677237133092027939926720578958896937390468879996502275754576674107647874360081656396820774976 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
