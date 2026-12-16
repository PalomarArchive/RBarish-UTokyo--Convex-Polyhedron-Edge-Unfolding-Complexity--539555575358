module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryExtraAxes01

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 17408 through 17471
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨5,23,16,4,3,4⟩,.distance 4 23512886366159215125717105187786555255654486938527490929891476860117430197437076581554438168041816051416325041480418932310955686),
  (⟨5,24,16,4,3,4⟩,.distance 4 23512886366159215125717105187786555255654486938527490929891476860117430197437076581554438168041816051416325041480418932310955686),
  (⟨348,17,22,4,3,3⟩,.modular []),
  (⟨348,18,22,4,3,3⟩,.modular []),
  (⟨348,23,16,4,3,3⟩,.modular []),
  (⟨348,24,16,4,3,3⟩,.modular []),
  (⟨348,23,22,4,4,4⟩,.modular [(4,7424577677400223645794502)]),
  (⟨348,24,22,4,4,4⟩,.modular [(4,7424577677400223645794502)])]
private def g1 : List (RowSpec × Method) := [
  (⟨178,17,22,4,3,4⟩,.lattice Bases.extraAxes18 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨178,18,22,4,3,4⟩,.lattice Bases.extraAxes18 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨178,23,16,4,3,4⟩,.lattice Bases.extraAxes18 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨178,24,16,4,3,4⟩,.lattice Bases.extraAxes18 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4)]
private def g2 : List (RowSpec × Method) := [
  (⟨178,17,16,4,3,3⟩,.modular []),
  (⟨178,18,16,4,3,3⟩,.modular []),
  (⟨178,17,22,4,3,3⟩,.modular []),
  (⟨178,18,22,4,3,3⟩,.modular []),
  (⟨178,23,16,4,3,3⟩,.modular []),
  (⟨178,24,16,4,3,3⟩,.modular [])]
private def g3 : List (RowSpec × Method) := [
  (⟨291,23,22,4,4,4⟩,.distance 4 337243763782074070328446791917640726372177680729288578561453555100538585888829807648207830171654291478282317012473821219),
  (⟨291,24,22,4,4,4⟩,.distance 4 337243763782074070328446791917640726372177680729288578561453555100538585888829807648207830171654291478282317012473821219),
  (⟨597,17,22,4,3,4⟩,.lattice Bases.extraAxes30 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨597,18,22,4,3,4⟩,.lattice Bases.extraAxes30 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨597,23,16,4,3,4⟩,.lattice Bases.extraAxes30 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4),
  (⟨597,24,16,4,3,4⟩,.lattice Bases.extraAxes30 [4,3,0,1,2,5,6,7,8,9,10,11,12] 4)]
private def g4 : List (RowSpec × Method) := [
  (⟨597,23,16,4,4,4⟩,.lattice Bases.extraAxes20 [4,3,0,1,2,5,6,7,8] 4),
  (⟨597,24,16,4,4,4⟩,.lattice Bases.extraAxes20 [4,3,0,1,2,5,6,7,8] 4),
  (⟨597,23,22,4,4,4⟩,.lattice Bases.extraAxes20 [4,3,0,1,2,5,6,7,8] 4),
  (⟨597,24,22,4,4,4⟩,.lattice Bases.extraAxes20 [4,3,0,1,2,5,6,7,8] 4),
  (⟨597,17,22,4,4,4⟩,.lattice Bases.extraAxes20 [4,3,0,1,2,5,6,7,8] 4),
  (⟨597,18,22,4,4,4⟩,.lattice Bases.extraAxes20 [4,3,0,1,2,5,6,7,8] 4)]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3++(g4))))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 17408 64 16877257415169684049819869495714475173273917401931715704286343715694088216987252170089120351810559238305208577818688 rows=true := by decide +kernel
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

theorem part272 (i : Nat) (lo : 17408≤i) (hi : i<17472) : CachedGap i :=
  block_sound 17408 64 16877257415169684049819869495714475173273917401931715704286343715694088216987252170089120351810559238305208577818688 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
