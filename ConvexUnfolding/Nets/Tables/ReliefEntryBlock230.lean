module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 14720 through 14783
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨1317,247,252,76,6,6⟩,.distance 4 1),
  (⟨1317,248,252,76,6,6⟩,.distance 4 1),
  (⟨1318,247,246,76,6,6⟩,.distance 4 1),
  (⟨1318,248,246,76,6,6⟩,.distance 4 1),
  (⟨1318,253,246,76,6,6⟩,.distance 4 1),
  (⟨1318,254,246,76,6,6⟩,.distance 4 1),
  (⟨1318,247,252,76,6,6⟩,.distance 4 1),
  (⟨1318,248,252,76,6,6⟩,.distance 4 1),
  (⟨1319,253,246,76,6,6⟩,.distance 4 1),
  (⟨1319,254,246,76,6,6⟩,.distance 4 1),
  (⟨1319,247,252,76,6,6⟩,.distance 4 1),
  (⟨1319,248,252,76,6,6⟩,.distance 4 1),
  (⟨1319,247,246,76,6,6⟩,.distance 4 1),
  (⟨1319,248,246,76,6,6⟩,.distance 4 1),
  (⟨1320,247,246,76,6,6⟩,.distance 4 1),
  (⟨1320,248,246,76,6,6⟩,.distance 4 1),
  (⟨1320,253,246,76,6,6⟩,.distance 4 1),
  (⟨1320,254,246,76,6,6⟩,.distance 4 1),
  (⟨1320,247,252,76,6,6⟩,.distance 4 1),
  (⟨1320,248,252,76,6,6⟩,.distance 4 1),
  (⟨1321,247,246,76,6,6⟩,.distance 4 1),
  (⟨1321,248,246,76,6,6⟩,.distance 4 1),
  (⟨1321,253,246,76,6,6⟩,.distance 4 1),
  (⟨1321,254,246,76,6,6⟩,.distance 4 1),
  (⟨1321,247,252,76,6,6⟩,.distance 4 1),
  (⟨1321,248,252,76,6,6⟩,.distance 4 1)]
private def g1 : List (RowSpec × Method) := [
  (⟨1322,247,246,76,6,6⟩,.distance 4 1),
  (⟨1322,248,246,76,6,6⟩,.distance 4 1),
  (⟨683,247,252,76,6,6⟩,.distance 4 1),
  (⟨683,248,252,76,6,6⟩,.distance 4 1),
  (⟨683,253,246,76,6,6⟩,.distance 4 1),
  (⟨683,254,246,76,6,6⟩,.distance 4 1),
  (⟨684,247,252,76,6,6⟩,.distance 4 1),
  (⟨684,248,252,76,6,6⟩,.distance 4 1),
  (⟨684,253,252,76,6,6⟩,.distance 4 1),
  (⟨684,254,252,76,6,6⟩,.distance 4 1),
  (⟨684,253,246,76,6,6⟩,.distance 4 1),
  (⟨684,254,246,76,6,6⟩,.distance 4 1)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 14720 64 23130933342788341304734775399063188120052233775511791815616793784686104250075490456061967676476551627653235435896896 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part230 (i : Nat) (lo : 14720≤i) (hi : i<14784) : CachedGap i :=
  block_sound 14720 64 23130933342788341304734775399063188120052233775511791815616793784686104250075490456061967676476551627653235435896896 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
