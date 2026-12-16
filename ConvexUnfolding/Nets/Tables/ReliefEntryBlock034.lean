module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 2176 through 2239
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨884,32,19,5,4,5⟩,.modular [(4,12178123080979469352579146)]),
  (⟨884,33,19,5,4,5⟩,.modular [(3,46846770750389353275617)]),
  (⟨886,20,31,5,4,5⟩,.modular [(8,409360461130734491999052)]),
  (⟨886,21,31,5,4,5⟩,.modular [(4,22466600344774523826670647)]),
  (⟨886,32,19,5,4,5⟩,.modular [(6,1374125712461030573166571)]),
  (⟨886,33,19,5,4,5⟩,.modular [(8,409360461130734491999052)]),
  (⟨891,20,31,5,4,5⟩,.modular [(3,89138069070206559763605)]),
  (⟨891,21,31,5,4,5⟩,.modular [(4,6578623959470251097144869)]),
  (⟨891,32,19,5,4,5⟩,.modular [(4,6578623959470251097144869)]),
  (⟨891,33,19,5,4,5⟩,.modular [(3,89138069070206559763605)]),
  (⟨888,20,31,5,4,5⟩,.modular [(3,134344904996700081875195)]),
  (⟨888,21,31,5,4,5⟩,.modular [(4,22905281311328557756471531)]),
  (⟨888,32,19,5,4,5⟩,.modular [(4,22905281311328557756471531)]),
  (⟨888,33,19,5,4,5⟩,.modular [(3,134344904996700081875195)])]
private def g1 : List (RowSpec × Method) := [
  (⟨890,20,31,5,4,5⟩,.modular [(8,268805529870614233918124)]),
  (⟨890,21,31,5,4,5⟩,.modular [(4,9445699086691854590195268)]),
  (⟨890,32,19,5,4,5⟩,.modular [(6,7566312479879278706790443)]),
  (⟨890,33,19,5,4,5⟩,.modular [(8,268805529870614233918124)]),
  (⟨895,20,31,5,4,5⟩,.modular [(3,21193509766630220303528)]),
  (⟨895,21,31,5,4,5⟩,.modular [(4,5403393824335817586880780)]),
  (⟨895,32,19,5,4,5⟩,.modular [(4,5403393824335817586880780)]),
  (⟨895,33,19,5,4,5⟩,.modular [(3,21193509766630220303528)]),
  (⟨892,20,31,5,4,5⟩,.modular [(3,11223546641353553491129)]),
  (⟨892,21,31,5,4,5⟩,.modular [(4,23426818802063097288779160)]),
  (⟨892,32,19,5,4,5⟩,.modular [(4,23426818802063097288779160)]),
  (⟨892,33,19,5,4,5⟩,.modular [(3,11223546641353553491129)])]
private def g2 : List (RowSpec × Method) := [
  (⟨894,20,31,5,4,5⟩,.modular [(8,312156525844972447788250)]),
  (⟨894,21,31,5,4,5⟩,.modular [(4,22466600345181164574155804)]),
  (⟨894,32,19,5,4,5⟩,.modular [(6,9649387919326825349992465)]),
  (⟨894,33,19,5,4,5⟩,.modular [(8,312156525844972447788250)])]
private def rows : List (RowSpec × Method) := g0++(g1++(g2))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 2176 64 18127503984552426779041600072681261892029357753415529300001600650956756227505759893993121421621835183712179763544128 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p2 : rowsOK g2=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 p2))

theorem part034 (i : Nat) (lo : 2176≤i) (hi : i<2240) : CachedGap i :=
  block_sound 2176 64 18127503984552426779041600072681261892029357753415529300001600650956756227505759893993121421621835183712179763544128 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
