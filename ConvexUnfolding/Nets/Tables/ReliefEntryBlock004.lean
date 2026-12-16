module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefModularQuick
public import ConvexUnfolding.Nets.Tables.ReliefEntryKey

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact modular checks for representative contacts 256 through 319
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨741,20,31,5,4,5⟩,.modular [(3,96126233778281657658463)]),
  (⟨741,21,31,5,4,5⟩,.modular [(4,16215571189029149713698494)]),
  (⟨741,32,19,5,4,5⟩,.modular [(4,16215571189029149713698494)]),
  (⟨741,33,19,5,4,5⟩,.modular [(3,96126233778281657658463)]),
  (⟨742,20,31,5,4,5⟩,.modular [(3,45129661199811673544420)]),
  (⟨742,21,31,5,4,5⟩,.modular [(4,4162126685187091514157217)]),
  (⟨742,32,19,5,4,5⟩,.modular [(4,4162126685187091514157217)]),
  (⟨742,33,19,5,4,5⟩,.modular [(3,45129661199811673544420)]),
  (⟨743,20,31,5,4,5⟩,.modular [(3,216698397884068854638122)]),
  (⟨743,21,31,5,4,5⟩,.modular [(4,6578623959481398810869666)]),
  (⟨743,32,19,5,4,5⟩,.modular [(4,6578623959481398810869666)]),
  (⟨743,33,19,5,4,5⟩,.modular [(3,216698397884068854638122)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 256 64 6870093388071091441403554898015919065659598359882428299016545313928676588614929662302899215722256433137842043224128 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part004 (i : Nat) (lo : 256≤i) (hi : i<320) : CachedGap i :=
  block_sound 256 64 6870093388071091441403554898015919065659598359882428299016545313928676588614929662302899215722256433137842043224128 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
