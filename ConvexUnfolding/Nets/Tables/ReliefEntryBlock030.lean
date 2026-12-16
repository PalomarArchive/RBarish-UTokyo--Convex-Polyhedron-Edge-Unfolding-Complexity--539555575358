module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1920 through 1983
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨840,20,31,5,4,5⟩,.modular [(3,198972694079730579227814)]),
  (⟨840,21,31,5,4,5⟩,.modular [(4,3845728609252809892777118)]),
  (⟨840,32,19,5,4,5⟩,.modular [(4,3845728609252809892777118)]),
  (⟨840,33,19,5,4,5⟩,.modular [(3,198972694079730579227814)]),
  (⟨841,20,31,5,4,5⟩,.modular [(3,94624424108597622237852)]),
  (⟨841,21,31,5,4,5⟩,.modular [(4,29221485552885623340596988)]),
  (⟨841,32,19,5,4,5⟩,.modular [(4,29221485552885623340596988)]),
  (⟨841,33,19,5,4,5⟩,.modular [(3,94624424108597622237852)]),
  (⟨842,20,31,5,4,5⟩,.modular [(3,91878944312337616729720)]),
  (⟨842,21,31,5,4,5⟩,.modular [(4,3618054731964592431854378)]),
  (⟨842,32,19,5,4,5⟩,.modular [(4,3618054731964592431854378)]),
  (⟨842,33,19,5,4,5⟩,.modular [(3,91878944312337616729720)])]
private def g1 : List (RowSpec × Method) := [
  (⟨844,20,31,5,4,5⟩,.modular [(3,6824070105953785151976)]),
  (⟨844,21,31,5,4,5⟩,.modular [(4,4882704761130055741888592)]),
  (⟨844,32,19,5,4,5⟩,.modular [(4,4882704761130055741888592)]),
  (⟨844,33,19,5,4,5⟩,.modular [(3,6824070105953785151976)]),
  (⟨845,20,31,5,4,5⟩,.modular [(10,219754212639046701292804)]),
  (⟨845,21,31,5,4,5⟩,.modular [(10,219754212639046701292804)]),
  (⟨845,32,19,5,4,5⟩,.modular [(4,36517405288654285395254406)]),
  (⟨845,33,19,5,4,5⟩,.modular [(10,219754212639046701292804)]),
  (⟨848,20,31,5,4,5⟩,.modular [(3,298224928093619984420452)]),
  (⟨848,21,31,5,4,5⟩,.modular [(4,14698011746181788949249438)]),
  (⟨848,32,19,5,4,5⟩,.modular [(4,14698011746181788949249438)]),
  (⟨848,33,19,5,4,5⟩,.modular [(3,298224928093619984420452)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1920 64 14375237425479563672313583371079490347828045630964714307429352284372218671611597260337541727223662514071506381963328 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part030 (i : Nat) (lo : 1920≤i) (hi : i<1984) : CachedGap i :=
  block_sound 1920 64 14375237425479563672313583371079490347828045630964714307429352284372218671611597260337541727223662514071506381963328 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
