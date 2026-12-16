module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 576 through 639
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨756,20,31,5,4,5⟩,.modular [(3,50585723870156121699080)]),
  (⟨756,21,31,5,4,5⟩,.modular [(4,24551283980639264402183282)]),
  (⟨756,32,19,5,4,5⟩,.modular [(4,24551283980639264402183282)]),
  (⟨756,33,19,5,4,5⟩,.modular [(3,50585723870156121699080)]),
  (⟨757,20,31,5,4,5⟩,.modular [(3,63337263387800609603979)]),
  (⟨757,21,31,5,4,5⟩,.modular [(3,63337263387800609603979)]),
  (⟨757,32,19,5,4,5⟩,.modular [(4,27721971519244939020448193)]),
  (⟨757,33,19,5,4,5⟩,.modular [(3,63337263387800609603979)]),
  (⟨758,20,31,5,4,5⟩,.modular [(3,166087742276430425414746)]),
  (⟨758,21,31,5,4,5⟩,.modular [(4,3618054731914532420808890)]),
  (⟨758,32,19,5,4,5⟩,.modular [(4,3618054731914532420808890)]),
  (⟨758,33,19,5,4,5⟩,.modular [(3,166087742276430425414746)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 576 64 6870093388089293811371730004075180301182843131676282231281563722168953143704285336825697605767038176106844698968128 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part009 (i : Nat) (lo : 576≤i) (hi : i<640) : CachedGap i :=
  block_sound 576 64 6870093388089293811371730004075180301182843131676282231281563722168953143704285336825697605767038176106844698968128 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
