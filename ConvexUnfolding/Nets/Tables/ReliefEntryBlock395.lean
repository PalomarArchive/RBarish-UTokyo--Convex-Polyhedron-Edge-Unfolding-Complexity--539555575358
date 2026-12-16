module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 25280 through 25343
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨5,256,255,78,6,6⟩,.modular []),
  (⟨194,256,255,78,6,6⟩,.modular []),
  (⟨194,257,255,78,6,6⟩,.distance 4 4181389724724491839037947176121567786563581),
  (⟨178,256,255,78,6,6⟩,.modular []),
  (⟨178,257,255,78,6,6⟩,.distance 4 696898287454081973172991196020261298765567),
  (⟨1103,256,255,78,6,6⟩,.modular []),
  (⟨1103,257,255,78,6,6⟩,.distance 4 1),
  (⟨1104,256,255,78,6,6⟩,.modular []),
  (⟨1104,257,255,78,6,6⟩,.distance 4 19513152048714295248843753488567316361764843)]
private def g1 : List (RowSpec × Method) := [
  (⟨1105,256,255,78,6,6⟩,.modular []),
  (⟨1105,257,255,78,6,6⟩,.distance 4 1),
  (⟨597,256,255,78,6,6⟩,.modular []),
  (⟨1106,256,255,78,6,6⟩,.modular []),
  (⟨1106,257,255,78,6,6⟩,.distance 4 607358917081030763513906739765499917355466346923299128812147205626),
  (⟨1107,256,255,78,6,6⟩,.modular []),
  (⟨1107,257,255,78,6,6⟩,.distance 4 800053009457589937574919155642513320241658116806543575646357256069),
  (⟨1108,256,255,78,6,6⟩,.modular []),
  (⟨1109,256,255,78,6,6⟩,.modular [])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 25280 64 10622212027386438424970976995617055151421082432074910819080503974124440950757984246374121027231841610931148694228992 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part395 (i : Nat) (lo : 25280≤i) (hi : i<25344) : CachedGap i :=
  block_sound 25280 64 10622212027386438424970976995617055151421082432074910819080503974124440950757984246374121027231841610931148694228992 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
