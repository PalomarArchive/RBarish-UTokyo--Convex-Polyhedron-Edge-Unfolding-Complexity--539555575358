module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1600 through 1663
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨780,20,31,5,4,5⟩,.modular [(3,23402801800470013613055)]),
  (⟨780,21,31,5,4,5⟩,.modular [(4,26366005141577933699161799)]),
  (⟨780,32,19,5,4,5⟩,.modular [(4,26366005141577933699161799)]),
  (⟨780,33,19,5,4,5⟩,.modular [(3,23402801800470013613055)]),
  (⟨781,20,31,5,4,5⟩,.modular [(3,159008222010851830275901)]),
  (⟨781,21,31,5,4,5⟩,.modular [(4,3845728609553601995316800)]),
  (⟨781,32,19,5,4,5⟩,.modular [(4,3845728609553601995316800)]),
  (⟨781,33,19,5,4,5⟩,.modular [(3,159008222010851830275901)]),
  (⟨782,20,31,5,4,5⟩,.modular [(3,274016398254444858780192)]),
  (⟨782,21,31,5,4,5⟩,.modular [(4,3618054731944127467106068)]),
  (⟨782,32,19,5,4,5⟩,.modular [(4,3618054731944127467106068)]),
  (⟨782,33,19,5,4,5⟩,.modular [(3,274016398254444858780192)])]
private def g1 : List (RowSpec × Method) := [
  (⟨783,20,31,5,4,5⟩,.modular [(8,195549385828175688833836)]),
  (⟨783,21,31,5,4,5⟩,.modular [(4,2416745734113230167540517)]),
  (⟨783,32,19,5,4,5⟩,.modular [(4,2416745734113230167540517)]),
  (⟨783,33,19,5,4,5⟩,.modular [(8,195549385828175688833836)]),
  (⟨784,20,31,5,4,5⟩,.modular [(3,80444041344127160647307)]),
  (⟨784,21,31,5,4,5⟩,.modular [(4,14698011745597179971756455)]),
  (⟨784,32,19,5,4,5⟩,.modular [(4,14698011745597179971756455)]),
  (⟨784,33,19,5,4,5⟩,.modular [(3,80444041344127160647307)]),
  (⟨786,20,31,5,4,5⟩,.modular [(3,173684180531775521977170)]),
  (⟨786,21,31,5,4,5⟩,.modular [(4,8312556395166335508165584)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1600 64 13124380011372779946399862768298722015970474379252308405783014229503432112816108694338117811697446342642594920792128 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part025 (i : Nat) (lo : 1600≤i) (hi : i<1664) : CachedGap i :=
  block_sound 1600 64 13124380011372779946399862768298722015970474379252308405783014229503432112816108694338117811697446342642594920792128 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
