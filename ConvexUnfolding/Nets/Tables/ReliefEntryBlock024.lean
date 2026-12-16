module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1536 through 1599
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨778,32,19,5,4,5⟩,.modular [(4,26366005141384901796635129)]),
  (⟨778,33,19,5,4,5⟩,.modular [(3,50457466136040107758851)]),
  (⟨776,20,31,5,4,5⟩,.modular [(3,135305477389543249585050)]),
  (⟨776,21,31,5,4,5⟩,.modular [(4,23064675313696509215722148)]),
  (⟨776,32,19,5,4,5⟩,.modular [(4,23064675313696509215722148)]),
  (⟨776,33,19,5,4,5⟩,.modular [(3,135305477389543249585050)]),
  (⟨777,20,31,5,4,5⟩,.modular [(3,112202764573971499429515)]),
  (⟨777,21,31,5,4,5⟩,.modular [(4,23064675313696509215722148)]),
  (⟨777,32,19,5,4,5⟩,.modular [(4,23064675313696509215722148)]),
  (⟨777,33,19,5,4,5⟩,.modular [(3,112202764573971499429515)]),
  (⟨785,20,31,5,4,5⟩,.modular [(3,110929514359578081670296)]),
  (⟨785,21,31,5,4,5⟩,.modular [(4,23064675313696509215722148)]),
  (⟨785,32,19,5,4,5⟩,.modular [(4,23064675313696509215722148)]),
  (⟨785,33,19,5,4,5⟩,.modular [(3,110929514359578081670296)])]
private def g1 : List (RowSpec × Method) := [
  (⟨779,20,31,5,4,5⟩,.modular [(3,111446440182413895033964)]),
  (⟨779,21,31,5,4,5⟩,.modular [(4,605072266023256727419476)]),
  (⟨779,32,19,5,4,5⟩,.modular [(4,605072266023256727419476)]),
  (⟨779,33,19,5,4,5⟩,.modular [(3,111446440182413895033964)]),
  (⟨789,20,31,5,4,5⟩,.modular [(3,132316285210951641179925)]),
  (⟨789,21,31,5,4,5⟩,.modular [(4,17492807044531999694277644)]),
  (⟨789,32,19,5,4,5⟩,.modular [(4,17492807044531999694277644)]),
  (⟨789,33,19,5,4,5⟩,.modular [(3,132316285210951641179925)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1536 64 13124380085911484967161867812344772449254085654124541397335755668364420880965578950845555978875664643653047649828928 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part024 (i : Nat) (lo : 1536≤i) (hi : i<1600) : CachedGap i :=
  block_sound 1536 64 13124380085911484967161867812344772449254085654124541397335755668364420880965578950845555978875664643653047649828928 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
