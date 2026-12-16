module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 26176 through 26239
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨1125,8,7,2,1,1⟩,.modular [(3,1418658098427377797686214)]),
  (⟨1125,9,7,2,1,1⟩,.modular [(3,1418658098427377797686214)]),
  (⟨1125,8,7,2,2,2⟩,.modular [(3,815645965424653899337066)]),
  (⟨1125,9,7,2,2,2⟩,.modular [(3,815645965424653899337066)]),
  (⟨1125,8,7,2,6,6⟩,.distance 4 390969548219637791251134349580292348644054868251551118396436534368),
  (⟨1125,9,7,2,6,6⟩,.distance 4 390969548219637791251134349580292348644054868251551118396436534368),
  (⟨1126,8,7,2,1,1⟩,.modular [(3,1384738028315923244098417)]),
  (⟨1126,9,7,2,1,1⟩,.modular [(3,1384738028315923244098417)]),
  (⟨1126,8,7,2,2,2⟩,.modular [(3,843735554696960246152218)]),
  (⟨1126,9,7,2,2,2⟩,.modular [(3,843735554696960246152218)]),
  (⟨1126,8,7,2,6,6⟩,.distance 4 1046470713346623063043439264191137661794448984380298178667989544445),
  (⟨1126,9,7,2,6,6⟩,.distance 4 1046470713346623063043439264191137661794448984380298178667989544445),
  (⟨1127,8,7,2,1,1⟩,.modular [(3,1163352954498867620390447)]),
  (⟨1127,9,7,2,1,1⟩,.modular [(3,1163352954498867620390447)])]
private def g1 : List (RowSpec × Method) := [
  (⟨1127,8,7,2,2,2⟩,.modular [(3,477781543993678978918944)]),
  (⟨1127,9,7,2,2,2⟩,.modular [(3,477781543993678978918944)]),
  (⟨1127,8,7,2,6,6⟩,.distance 4 109129267502664208505763094523242400838480473581505607434551914311),
  (⟨1127,9,7,2,6,6⟩,.distance 4 109129267502664208505763094523242400838480473581505607434551914311)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 26176 64 10622665332236618093243661814681047091951177583835761555884958231774587943324987337237140070135024453608953096699968 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part409 (i : Nat) (lo : 26176≤i) (hi : i<26240) : CachedGap i :=
  block_sound 26176 64 10622665332236618093243661814681047091951177583835761555884958231774587943324987337237140070135024453608953096699968 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
