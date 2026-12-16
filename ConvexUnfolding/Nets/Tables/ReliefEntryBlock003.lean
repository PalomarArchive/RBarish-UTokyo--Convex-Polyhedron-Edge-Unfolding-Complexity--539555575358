module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 192 through 255
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨715,20,31,5,4,5⟩,.modular [(3,15205597340489829267853)]),
  (⟨715,21,31,5,4,5⟩,.modular [(4,26366005141705863611410703)]),
  (⟨715,32,19,5,4,5⟩,.modular [(4,26366005141705863611410703)]),
  (⟨715,33,19,5,4,5⟩,.modular [(3,15205597340489829267853)]),
  (⟨739,20,31,5,4,5⟩,.modular [(3,107574275547810204179127)]),
  (⟨739,21,31,5,4,5⟩,.modular [(4,4882704761370190866180699)]),
  (⟨739,32,19,5,4,5⟩,.modular [(4,4882704761370190866180699)]),
  (⟨739,33,19,5,4,5⟩,.modular [(3,107574275547810204179127)]),
  (⟨740,20,31,5,4,5⟩,.modular [(8,379651555673178885239168)]),
  (⟨740,21,31,5,4,5⟩,.modular [(4,12182522133218595126457732)]),
  (⟨740,32,19,5,4,5⟩,.modular [(6,4298233318577988413533783)]),
  (⟨740,33,19,5,4,5⟩,.modular [(8,379651555673178885239168)])]
private def rows : List (RowSpec × Method) := g0

set_option maxRecDepth 16000 in
private theorem keys : keysOK 192 64 6870093388071091441403290018671186810886056115145347898416664795469305757156067629645980918186209588997745216323648 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  p0

theorem part003 (i : Nat) (lo : 192≤i) (hi : i<256) : CachedGap i :=
  block_sound 192 64 6870093388071091441403290018671186810886056115145347898416664795469305757156067629645980918186209588997745216323648 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
