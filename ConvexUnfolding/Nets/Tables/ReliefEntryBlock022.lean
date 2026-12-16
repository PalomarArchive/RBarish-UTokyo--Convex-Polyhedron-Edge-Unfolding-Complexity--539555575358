module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1408 through 1471
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨588,20,31,5,4,5⟩,.modular [(3,96766229831286289852411)]),
  (⟨588,21,31,5,4,5⟩,.modular [(4,11105549973178657113516244)]),
  (⟨588,32,19,5,4,5⟩,.modular [(4,11105549973178657113516244)]),
  (⟨588,33,19,5,4,5⟩,.modular [(3,96766229831286289852411)]),
  (⟨769,20,31,5,4,5⟩,.modular [(3,190873393222634854818646)]),
  (⟨769,21,31,5,4,5⟩,.modular [(4,3646458312212215410076767)]),
  (⟨769,32,19,5,4,5⟩,.modular [(4,3646458312212215410076767)]),
  (⟨769,33,19,5,4,5⟩,.modular [(3,190873393222634854818646)]),
  (⟨770,20,31,5,4,5⟩,.modular [(3,82694331383658458677883)]),
  (⟨770,21,31,5,4,5⟩,.modular [(4,9164504827972055616991693)]),
  (⟨770,32,19,5,4,5⟩,.modular [(4,9164504827972055616991693)]),
  (⟨770,33,19,5,4,5⟩,.modular [(3,82694331383658458677883)])]
private def g1 : List (RowSpec × Method) := [
  (⟨774,20,31,5,4,5⟩,.modular [(3,199385603614668277915513)]),
  (⟨774,21,31,5,4,5⟩,.modular [(4,22388311137858927264761879)]),
  (⟨774,32,19,5,4,5⟩,.modular [(4,22388311137858927264761879)]),
  (⟨774,33,19,5,4,5⟩,.modular [(3,199385603614668277915513)]),
  (⟨349,20,31,5,4,5⟩,.modular [(3,62210261735879121071973)]),
  (⟨349,21,31,5,4,5⟩,.modular [(4,9164504827717613742206786)]),
  (⟨349,32,19,5,4,5⟩,.modular [(4,9164504827717613742206786)]),
  (⟨349,33,19,5,4,5⟩,.modular [(3,62210261735879121071973)]),
  (⟨350,20,31,5,4,5⟩,.modular [(3,140203025542582774331907)]),
  (⟨350,21,31,5,4,5⟩,.modular [(4,5570817222032192038979391)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1408 64 13124380011372779946399862768298722015970474379252308405783014229503432112816108694338117811697446342642597101830208 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part022 (i : Nat) (lo : 1408≤i) (hi : i<1472) : CachedGap i :=
  block_sound 1408 64 13124380011372779946399862768298722015970474379252308405783014229503432112816108694338117811697446342642597101830208 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
