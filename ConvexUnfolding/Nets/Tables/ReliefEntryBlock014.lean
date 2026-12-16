module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 896 through 959
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨561,20,31,5,4,5⟩,.modular [(8,42595958295242295279076)]),
  (⟨561,21,31,5,4,5⟩,.modular [(4,11055559909472502996772337)]),
  (⟨561,32,19,5,4,5⟩,.modular [(6,1555050779139259013324534)]),
  (⟨561,33,19,5,4,5⟩,.modular [(8,42595958295242295279076)]),
  (⟨562,20,31,5,4,5⟩,.modular [(8,70759889822457889616322)]),
  (⟨562,21,31,5,4,5⟩,.modular [(4,15219896246539338298842351)]),
  (⟨562,32,19,5,4,5⟩,.modular [(4,15219896246539338298842351)]),
  (⟨562,33,19,5,4,5⟩,.modular [(8,70759889822457889616322)]),
  (⟨563,20,31,5,4,5⟩,.modular [(8,60611164490742546428281)]),
  (⟨563,21,31,5,4,5⟩,.modular [(4,20811544510540776015638107)]),
  (⟨563,32,19,5,4,5⟩,.modular [(4,20811544510540776015638107)]),
  (⟨563,33,19,5,4,5⟩,.modular [(8,60611164490742546428281)])]
private def g1 : List (RowSpec × Method) := [
  (⟨564,20,31,5,4,5⟩,.modular [(8,38195039493291243713017)]),
  (⟨564,21,31,5,4,5⟩,.modular [(4,11105549973087231245397032)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 896 64 8120950653100465125793000533359850421674864218100420964209071407347105026280897433609739501211110275382160937713728 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part014 (i : Nat) (lo : 896≤i) (hi : i<960) : CachedGap i :=
  block_sound 896 64 8120950653100465125793000533359850421674864218100420964209071407347105026280897433609739501211110275382160937713728 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
