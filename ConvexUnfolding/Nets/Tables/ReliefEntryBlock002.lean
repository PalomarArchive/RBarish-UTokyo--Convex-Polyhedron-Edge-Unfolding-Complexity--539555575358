module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 128 through 191
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨589,32,19,5,4,5⟩,.modular [(9,242596531820028168593415)]),
  (⟨589,33,19,5,4,5⟩,.modular [(9,242596531820028168593415)]),
  (⟨712,20,31,5,4,5⟩,.modular [(3,292482250739624287695468)]),
  (⟨712,21,31,5,4,5⟩,.modular [(4,5570817203725332398857483)]),
  (⟨712,32,19,5,4,5⟩,.modular [(4,5570817203725332398857483)]),
  (⟨712,33,19,5,4,5⟩,.modular [(3,292482250739624287695468)]),
  (⟨713,20,31,5,4,5⟩,.modular [(8,422613757212677432388270)]),
  (⟨713,21,31,5,4,5⟩,.modular [(6,25575679507586389134950660)]),
  (⟨713,32,19,5,4,5⟩,.modular [(6,25575679507586389134950660)]),
  (⟨713,33,19,5,4,5⟩,.modular [(8,422613757212677432388270)]),
  (⟨714,20,31,5,4,5⟩,.modular [(3,269811073362472442594591)]),
  (⟨714,21,31,5,4,5⟩,.modular [(4,11055559910010965110269896)]),
  (⟨714,32,19,5,4,5⟩,.modular [(4,11055559910010965110269896)]),
  (⟨714,33,19,5,4,5⟩,.modular [(3,269811073362472442594591)])]
private def g1 : List (RowSpec × Method) := [
  (⟨715,20,31,5,4,5⟩,.modular [(3,15205597340489829267853)]),
  (⟨715,21,31,5,4,5⟩,.modular [(4,26366005141705863611410703)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 128 64 9371807992668543832029397008788943509775110021675333284017564386522492365147557158586334022168698045265636302782528 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part002 (i : Nat) (lo : 128≤i) (hi : i<192) : CachedGap i :=
  block_sound 128 64 9371807992668543832029397008788943509775110021675333284017564386522492365147557158586334022168698045265636302782528 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
