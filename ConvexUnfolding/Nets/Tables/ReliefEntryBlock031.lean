module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1984 through 2047
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨849,20,31,5,4,5⟩,.modular [(3,175887842671525777993424)]),
  (⟨849,21,31,5,4,5⟩,.modular [(4,9164504827717613742206786)]),
  (⟨849,32,19,5,4,5⟩,.modular [(4,9164504827717613742206786)]),
  (⟨849,33,19,5,4,5⟩,.modular [(3,175887842671525777993424)]),
  (⟨850,20,31,5,4,5⟩,.modular [(3,139893828330997005511603)]),
  (⟨850,21,31,5,4,5⟩,.modular [(4,5570817222032192038979391)]),
  (⟨850,32,19,5,4,5⟩,.modular [(4,5570817222032192038979391)]),
  (⟨850,33,19,5,4,5⟩,.modular [(3,139893828330997005511603)]),
  (⟨874,20,31,5,4,5⟩,.modular [(3,55637841450010222120212)]),
  (⟨874,21,31,5,4,5⟩,.modular [(4,20111222874588397858542561)]),
  (⟨874,32,19,5,4,5⟩,.modular [(4,20111222874588397858542561)]),
  (⟨874,33,19,5,4,5⟩,.modular [(3,55637841450010222120212)])]
private def g1 : List (RowSpec × Method) := [
  (⟨882,20,31,5,4,5⟩,.modular [(3,142864228395282351894329)]),
  (⟨882,21,31,5,4,5⟩,.modular [(4,11257411693868307858690615)]),
  (⟨882,32,19,5,4,5⟩,.modular [(4,11257411693868307858690615)]),
  (⟨882,33,19,5,4,5⟩,.modular [(3,142864228395282351894329)]),
  (⟨875,20,31,5,4,5⟩,.modular [(3,52463721379456349382189)]),
  (⟨875,21,31,5,4,5⟩,.modular [(4,1568046493941579812971609)]),
  (⟨875,32,19,5,4,5⟩,.modular [(4,1568046493941579812971609)]),
  (⟨875,33,19,5,4,5⟩,.modular [(3,52463721379456349382189)]),
  (⟨885,20,31,5,4,5⟩,.modular [(3,57727479824532591801844)]),
  (⟨885,21,31,5,4,5⟩,.modular [(4,8281689461454907792806079)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1984 64 13124380011372779946399862768298722015970474379252308405783014229503432112816108694338117811697446342642594920792128 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part031 (i : Nat) (lo : 1984≤i) (hi : i<2048) : CachedGap i :=
  block_sound 1984 64 13124380011372779946399862768298722015970474379252308405783014229503432112816108694338117811697446342642594920792128 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
