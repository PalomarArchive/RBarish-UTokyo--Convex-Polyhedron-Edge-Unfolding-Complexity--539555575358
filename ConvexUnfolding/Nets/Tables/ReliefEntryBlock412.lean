module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 26368 through 26431
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨1134,8,7,2,2,2⟩,.modular [(8,335322928848863298980128)]),
  (⟨1134,9,7,2,2,2⟩,.modular [(8,335322928848863298980128)]),
  (⟨1135,8,7,2,1,1⟩,.modular [(3,391470832942217412104102)]),
  (⟨1135,9,7,2,1,1⟩,.modular [(3,391470832942217412104102)]),
  (⟨1135,8,7,2,2,2⟩,.modular [(3,1289832015294613251447125)]),
  (⟨1135,9,7,2,2,2⟩,.modular [(3,1289832015294613251447125)]),
  (⟨1135,8,7,2,6,6⟩,.distance 4 501927338065415242223430951781043816766116879477396446113003003341),
  (⟨1135,9,7,2,6,6⟩,.distance 4 501927338065415242223430951781043816766116879477396446113003003341),
  (⟨1136,8,7,2,2,2⟩,.modular [(3,27995041005023875806502)]),
  (⟨1136,9,7,2,2,2⟩,.modular [(3,27995041005023875806502)]),
  (⟨1136,8,7,2,6,6⟩,.distance 4 708848927389674666140437044478373704124532300961547815981463320291),
  (⟨1136,9,7,2,6,6⟩,.distance 4 708848927389674666140437044478373704124532300961547815981463320291),
  (⟨1137,8,7,2,1,1⟩,.modular [(3,1080216678828556160146041)]),
  (⟨1137,9,7,2,1,1⟩,.modular [(4,40)])]
private def g1 : List (RowSpec × Method) := [
  (⟨1137,8,7,2,2,2⟩,.modular [(3,933014044803464383928337)]),
  (⟨1137,9,7,2,2,2⟩,.modular [(3,933014044803464383928337)]),
  (⟨1137,8,7,2,6,6⟩,.distance 4 990149170789297426219723938533712002345574987462015629803311963536),
  (⟨1137,9,7,2,6,6⟩,.distance 4 990149170789297426219723938533712002345574987462015629803311963536)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 26368 64 10622665406793525482888631354101907763447618465933116911877123020923537890456700410703675857259561526161656985165888 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part412 (i : Nat) (lo : 26368≤i) (hi : i<26432) : CachedGap i :=
  block_sound 26368 64 10622665406793525482888631354101907763447618465933116911877123020923537890456700410703675857259561526161656985165888 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
