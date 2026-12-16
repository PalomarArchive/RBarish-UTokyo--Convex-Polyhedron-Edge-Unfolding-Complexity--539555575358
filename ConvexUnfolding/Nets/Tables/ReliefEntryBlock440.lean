module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes00
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes01

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 28160 through 28223
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨348,14,10,3,2,2⟩,.lattice Bases.extraAxes13 [4,0,3,1,2,5,6,7,8] 4),
  (⟨348,15,10,3,2,2⟩,.lattice Bases.extraAxes13 [4,0,3,1,2,5,6,7,8] 4),
  (⟨348,14,10,3,6,6⟩,.distance 4 2439144006089286906105469186070914545308243),
  (⟨348,15,10,3,6,6⟩,.distance 4 2439144006089286906105469186070914545308243),
  (⟨348,14,13,3,6,6⟩,.distance 4 2439144006089286906105469186070914545308243),
  (⟨348,15,13,3,6,6⟩,.distance 4 2439144006089286906105469186070914545308243)]
private def g1 : List (RowSpec × Method) := [
  (⟨178,11,13,3,2,3⟩,.lattice Bases.extraAxes22 [5,3,0,1,2,4,6,7,8,9,10,11,12] 9),
  (⟨178,12,13,3,2,3⟩,.lattice Bases.extraAxes22 [5,3,0,1,2,4,6,7,8,9,10,11,12] 9),
  (⟨178,14,10,3,2,3⟩,.lattice Bases.extraAxes22 [5,3,0,1,2,4,6,7,8,9,10,11,12] 9),
  (⟨178,15,10,3,2,3⟩,.lattice Bases.extraAxes22 [5,3,0,1,2,4,6,7,8,9,10,11,12] 9)]
private def g2 : List (RowSpec × Method) := [
  (⟨178,11,13,3,2,2⟩,.distance 5 926289816155477827698939583330168653102542624351234941333049309960522897294577958647489992133519449120677483485562597503),
  (⟨178,12,13,3,2,2⟩,.distance 5 926289816155477827698939583330168653102542624351234941333049309960522897294577958647489992133519449120677483485562597503),
  (⟨178,14,10,3,2,2⟩,.distance 5 926289816155477827698939583330168653102542624351234941333049309960522897294577958647489992133519449120677483485562597503),
  (⟨178,15,10,3,2,2⟩,.distance 5 926289816155477827698939583330168653102542624351234941333049309960522897294577958647489992133519449120677483485562597503),
  (⟨178,14,10,3,3,3⟩,.modular []),
  (⟨178,15,10,3,3,3⟩,.modular []),
  (⟨178,14,13,3,3,3⟩,.modular []),
  (⟨178,15,13,3,3,3⟩,.modular []),
  (⟨178,11,13,3,3,3⟩,.modular []),
  (⟨178,12,13,3,3,3⟩,.modular [])]
private def g3 : List (RowSpec × Method) := [
  (⟨1103,11,10,3,2,2⟩,.distance 5 22690884309353237239395074916367796130004523149193010906914988512600490707153045927000100283616623191601649309521879867406),
  (⟨1103,12,10,3,2,2⟩,.distance 5 22690884309353237239395074916367796130004523149193010906914988512600490707153045927000100283616623191601649309521879867406),
  (⟨1103,14,10,3,3,3⟩,.distance 6 2134279788822212114047260395680135515868697787988654358702298178524051690495033844),
  (⟨1103,15,10,3,3,3⟩,.distance 6 2134279788822212114047260395680135515868697787988654358702298178524051690495033844),
  (⟨1103,11,13,3,3,3⟩,.distance 6 2134279788822212114047260395680135515868697787988654358702298178524051690495033844)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3)))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 28160 64 14980820762490865481261101556883366943908778946866238662681751638943324154040119106077621854426391381339325109370944 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p2 : rowsOK g2=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p3 : rowsOK g3=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 (rowsOK_append _ _ p2 p3)))

theorem part440 (i : Nat) (lo : 28160≤i) (hi : i<28224) : CachedGap i :=
  block_sound 28160 64 14980820762490865481261101556883366943908778946866238662681751638943324154040119106077621854426391381339325109370944 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
