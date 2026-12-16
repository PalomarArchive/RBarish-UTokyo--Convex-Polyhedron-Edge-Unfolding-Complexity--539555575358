module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 64 through 127
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨348,20,31,5,4,5⟩,.distance 4 13279963130449319820738509128676398789683950165974400456882634685899382566338519897),
  (⟨348,21,31,5,4,5⟩,.distance 4 13279963130449319820738509128676398789683950165974400456882634685899382566338519897),
  (⟨348,32,19,5,4,5⟩,.distance 4 13279963130449319820738509128676398789683950165974400456882634685899382566338519897),
  (⟨348,33,19,5,4,5⟩,.distance 4 13279963130449319820738509128676398789683950165974400456882634685899382566338519897),
  (⟨597,20,31,5,4,5⟩,.modular [(12,2631979830746066853269)]),
  (⟨597,21,31,5,4,5⟩,.modular [(12,2631979830746066853269)]),
  (⟨597,32,19,5,4,5⟩,.modular [(12,2631979830746066853269)]),
  (⟨597,33,19,5,4,5⟩,.modular [(12,2631979830746066853269)]),
  (⟨589,20,31,5,4,5⟩,.modular [(9,242596531820028168593415)]),
  (⟨589,21,31,5,4,5⟩,.modular [(9,242596531820028168593415)]),
  (⟨589,32,19,5,4,5⟩,.modular [(9,242596531820028168593415)]),
  (⟨589,33,19,5,4,5⟩,.modular [(9,242596531820028168593415)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 64 64 6870093388089293810286784272719669666775406217482180320086144152049099264697645236856030288043107101940011877269568 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part001 (i : Nat) (lo : 64≤i) (hi : i<128) : CachedGap i :=
  block_sound 64 64 6870093388089293810286784272719669666775406217482180320086144152049099264697645236856030288043107101940011877269568 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
