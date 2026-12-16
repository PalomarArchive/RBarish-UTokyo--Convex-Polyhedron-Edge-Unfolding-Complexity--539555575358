module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1344 through 1407
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨584,20,31,5,4,5⟩,.modular [(8,145554021645076534357544)]),
  (⟨584,21,31,5,4,5⟩,.modular [(4,11055559909370813184337067)]),
  (⟨584,32,19,5,4,5⟩,.modular [(4,11055559909370813184337067)]),
  (⟨584,33,19,5,4,5⟩,.modular [(8,145554021645076534357544)]),
  (⟨585,20,31,5,4,5⟩,.modular [(3,309302158695438430885755)]),
  (⟨585,21,31,5,4,5⟩,.modular [(4,6578623959630764770268561)]),
  (⟨585,32,19,5,4,5⟩,.modular [(4,6578623959630764770268561)]),
  (⟨585,33,19,5,4,5⟩,.modular [(3,309302158695438430885755)]),
  (⟨586,20,31,5,4,5⟩,.modular [(8,51895623452393622065423)]),
  (⟨586,21,31,5,4,5⟩,.modular [(4,3646458312158282812556933)]),
  (⟨586,32,19,5,4,5⟩,.modular [(4,3646458312158282812556933)]),
  (⟨586,33,19,5,4,5⟩,.modular [(8,51895623452393622065423)])]
private def g1 : List (RowSpec × Method) := [
  (⟨587,20,31,5,4,5⟩,.modular [(8,246465450163005050702581)]),
  (⟨587,21,31,5,4,5⟩,.modular [(4,8621127585810802475385727)]),
  (⟨587,32,19,5,4,5⟩,.modular [(6,11906604168914688007688015)]),
  (⟨587,33,19,5,4,5⟩,.modular [(8,246465450163005050702581)]),
  (⟨588,20,31,5,4,5⟩,.modular [(3,96766229831286289852411)]),
  (⟨588,21,31,5,4,5⟩,.modular [(4,11105549973178657113516244)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1344 64 10622665332236622536096431650829286218822784171780766784396264639362706408598180647032865002214667081206829417242688 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part021 (i : Nat) (lo : 1344≤i) (hi : i<1408) : CachedGap i :=
  block_sound 1344 64 10622665332236622536096431650829286218822784171780766784396264639362706408598180647032865002214667081206829417242688 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
