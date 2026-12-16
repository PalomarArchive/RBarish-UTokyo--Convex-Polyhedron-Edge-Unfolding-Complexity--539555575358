module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 3008 through 3071
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨25,5,4,1,5,5⟩,.modular [(3,720918162799982396967012)]),
  (⟨25,6,4,1,5,5⟩,.modular [(3,720918162799982396967012)]),
  (⟨26,5,4,1,5,5⟩,.modular [(3,2683429882059449837804539)]),
  (⟨26,6,4,1,5,5⟩,.modular [(3,2683429882059449837804539)]),
  (⟨27,5,4,1,0,0⟩,.modular [(3,2442412974416777294280086)]),
  (⟨27,6,4,1,0,0⟩,.distance 4 104494715312896395708340259397171635784025498244195672861952225745934477012206682390252980988405499150226321132),
  (⟨27,5,4,1,5,5⟩,.modular [(3,2124096027043243291322732)]),
  (⟨27,6,4,1,5,5⟩,.modular [(3,2124096027043243291322732)]),
  (⟨27,5,4,1,6,6⟩,.distance 4 178456453123886137419964182104844788069736952916124088960408037971),
  (⟨27,6,4,1,6,6⟩,.distance 4 178456453123886137419964182104844788069736952916124088960408037971),
  (⟨28,5,4,1,5,5⟩,.modular [(3,3005145406077794519742671)]),
  (⟨28,6,4,1,5,5⟩,.modular [(3,3005145406077794519742671)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 3008 64 6870093388089293811371465189398256817991628233723098414203515372586737563354034994101026270668129603551730451882048 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part047 (i : Nat) (lo : 3008≤i) (hi : i<3072) : CachedGap i :=
  block_sound 3008 64 6870093388089293811371465189398256817991628233723098414203515372586737563354034994101026270668129603551730451882048 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
