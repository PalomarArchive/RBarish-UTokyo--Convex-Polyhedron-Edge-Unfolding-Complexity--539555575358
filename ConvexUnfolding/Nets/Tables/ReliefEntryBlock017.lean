module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1088 through 1151
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨570,32,19,5,4,5⟩,.modular [(4,24551283980676820330839273)]),
  (⟨570,33,19,5,4,5⟩,.modular [(8,296859310369154989940377)]),
  (⟨571,20,31,5,4,5⟩,.modular [(8,62167723012521139183347)]),
  (⟨571,21,31,5,4,5⟩,.modular [(4,17894478740883330011517302)]),
  (⟨571,32,19,5,4,5⟩,.modular [(6,4837727997318666585472720)]),
  (⟨571,33,19,5,4,5⟩,.modular [(8,62167723012521139183347)]),
  (⟨572,20,31,5,4,5⟩,.modular [(8,106377335786769151450394)]),
  (⟨572,21,31,5,4,5⟩,.modular [(4,11105549975886073064864982)]),
  (⟨572,32,19,5,4,5⟩,.modular [(4,11105549975886073064864982)]),
  (⟨572,33,19,5,4,5⟩,.modular [(8,106377335786769151450394)]),
  (⟨573,20,31,5,4,5⟩,.modular [(3,121492576423995680160115)]),
  (⟨573,21,31,5,4,5⟩,.modular [(4,8312556395685090294582362)]),
  (⟨573,32,19,5,4,5⟩,.modular [(4,8312556395685090294582362)]),
  (⟨573,33,19,5,4,5⟩,.modular [(3,121492576423995680160115)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1088 64 8120950727657368072585465115945628144453113079898135254339851277169374378726703167020770985734022470731672395710528 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part017 (i : Nat) (lo : 1088≤i) (hi : i<1152) : CachedGap i :=
  block_sound 1088 64 8120950727657368072585465115945628144453113079898135254339851277169374378726703167020770985734022470731672395710528 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
