module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 2112 through 2175
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨889,32,19,5,4,5⟩,.modular [(4,6578623959125078639251427)]),
  (⟨889,33,19,5,4,5⟩,.modular [(3,163112062311929655253083)]),
  (⟨880,20,31,5,4,5⟩,.modular [(3,261939323500940131712225)]),
  (⟨880,21,31,5,4,5⟩,.modular [(4,25935751284744639295486041)]),
  (⟨880,32,19,5,4,5⟩,.modular [(4,25935751284744639295486041)]),
  (⟨880,33,19,5,4,5⟩,.modular [(3,261939323500940131712225)]),
  (⟨883,20,31,5,4,5⟩,.modular [(3,106736728078639340649046)]),
  (⟨883,21,31,5,4,5⟩,.modular [(4,8312556395422216941029001)]),
  (⟨883,32,19,5,4,5⟩,.modular [(4,8312556395422216941029001)]),
  (⟨883,33,19,5,4,5⟩,.modular [(3,106736728078639340649046)]),
  (⟨881,20,31,5,4,5⟩,.modular [(8,574113069534426579522905)]),
  (⟨881,21,31,5,4,5⟩,.modular [(4,15219896246927340512318991)]),
  (⟨881,32,19,5,4,5⟩,.modular [(6,174088038266969489138800)]),
  (⟨881,33,19,5,4,5⟩,.modular [(8,574113069534426579522905)])]
private def g1 : List (RowSpec × Method) := [
  (⟨893,20,31,5,4,5⟩,.modular [(3,146573373269952125897379)]),
  (⟨893,21,31,5,4,5⟩,.modular [(4,12182522133513572155284396)]),
  (⟨893,32,19,5,4,5⟩,.modular [(4,12182522133513572155284396)]),
  (⟨893,33,19,5,4,5⟩,.modular [(3,146573373269952125897379)]),
  (⟨887,20,31,5,4,5⟩,.modular [(3,125791149799202203308517)]),
  (⟨887,21,31,5,4,5⟩,.modular [(4,8281689461129923841133827)]),
  (⟨887,32,19,5,4,5⟩,.modular [(4,8281689461129923841133827)]),
  (⟨887,33,19,5,4,5⟩,.modular [(3,125791149799202203308517)]),
  (⟨884,20,31,5,4,5⟩,.modular [(3,46846770750389353275617)]),
  (⟨884,21,31,5,4,5⟩,.modular [(4,12178123080979469352579146)]),
  (⟨884,32,19,5,4,5⟩,.modular [(4,12178123080979469352579146)]),
  (⟨884,33,19,5,4,5⟩,.modular [(3,46846770750389353275617)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 2112 64 15625789379973172315530633473145583083446612456266320825941273838246512363119136189401890806326970501748075171938368 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part033 (i : Nat) (lo : 2112≤i) (hi : i<2176) : CachedGap i :=
  block_sound 2112 64 15625789379973172315530633473145583083446612456266320825941273838246512363119136189401890806326970501748075171938368 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
