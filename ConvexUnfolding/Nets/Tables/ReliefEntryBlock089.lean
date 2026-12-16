module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 5696 through 5759
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨61,5,4,1,0,5⟩,.modular [(3,16337226440037746388991)]),
  (⟨61,6,4,1,0,5⟩,.modular [(3,16337226440037746388991)]),
  (⟨61,5,4,1,0,0⟩,.modular [(3,415097856996982663278591)]),
  (⟨61,6,4,1,0,0⟩,.modular [(3,415097856996982663278591)]),
  (⟨62,5,4,1,0,5⟩,.modular [(8,2128210332299857305156)]),
  (⟨62,6,4,1,0,5⟩,.modular [(8,2128210332299857305156)]),
  (⟨62,5,4,1,0,0⟩,.distance 4 10434256745353037002008828601102884768268986278392578612842850691760580922847048797),
  (⟨62,6,4,1,0,0⟩,.modular [(8,66867846927667956938)]),
  (⟨768,5,4,1,0,5⟩,.modular [(3,729622219585034150068223)]),
  (⟨768,6,4,1,0,5⟩,.modular [(3,729622219585034150068223)]),
  (⟨768,5,4,1,5,5⟩,.modular [(3,16861111051777875854776)]),
  (⟨768,6,4,1,5,5⟩,.modular [(3,16861111051777875854776)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 5696 64 6870093388089293811371730068727201034455106611875974490368272935228252748775408934141148815509781949798158182907968 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part089 (i : Nat) (lo : 5696≤i) (hi : i<5760) : CachedGap i :=
  block_sound 5696 64 6870093388089293811371730068727201034455106611875974490368272935228252748775408934141148815509781949798158182907968 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
