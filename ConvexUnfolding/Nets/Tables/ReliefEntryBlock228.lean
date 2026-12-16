module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 14592 through 14655
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨1101,247,252,76,6,6⟩,.distance 4 1),
  (⟨1101,248,252,76,6,6⟩,.distance 4 1),
  (⟨1101,253,252,76,6,6⟩,.distance 4 1),
  (⟨1101,254,252,76,6,6⟩,.distance 4 1),
  (⟨1101,253,246,76,6,6⟩,.distance 4 1),
  (⟨1101,254,246,76,6,6⟩,.distance 4 1),
  (⟨1102,253,252,76,6,6⟩,.distance 4 1),
  (⟨1102,254,252,76,6,6⟩,.distance 4 1),
  (⟨1102,253,246,76,6,6⟩,.distance 4 1),
  (⟨1102,254,246,76,6,6⟩,.distance 4 1),
  (⟨1102,247,252,76,6,6⟩,.distance 4 1),
  (⟨1102,248,252,76,6,6⟩,.distance 4 1),
  (⟨194,248,252,76,6,6⟩,.distance 4 1),
  (⟨194,248,246,76,6,6⟩,.distance 4 1),
  (⟨589,247,246,76,6,6⟩,.distance 4 1),
  (⟨589,248,246,76,6,6⟩,.distance 4 1),
  (⟨589,248,252,76,6,6⟩,.distance 4 1),
  (⟨710,247,246,76,6,6⟩,.distance 4 1),
  (⟨710,248,246,76,6,6⟩,.distance 4 1),
  (⟨710,253,246,76,6,6⟩,.distance 4 1),
  (⟨710,254,246,76,6,6⟩,.distance 4 1),
  (⟨710,247,252,76,6,6⟩,.distance 4 1),
  (⟨710,248,252,76,6,6⟩,.distance 4 1),
  (⟨711,247,246,76,6,6⟩,.distance 4 1),
  (⟨711,248,246,76,6,6⟩,.distance 4 1),
  (⟨711,253,246,76,6,6⟩,.distance 4 1),
  (⟨711,254,246,76,6,6⟩,.distance 4 1),
  (⟨711,247,252,76,6,6⟩,.distance 4 1),
  (⟨711,248,252,76,6,6⟩,.distance 4 1)]
private def g1 : List (RowSpec × Method) := [
  (⟨712,247,246,76,6,6⟩,.distance 4 1),
  (⟨712,248,246,76,6,6⟩,.distance 4 1),
  (⟨712,253,246,76,6,6⟩,.distance 4 1),
  (⟨712,254,246,76,6,6⟩,.distance 4 1),
  (⟨712,247,252,76,6,6⟩,.distance 4 1),
  (⟨712,248,252,76,6,6⟩,.distance 4 1),
  (⟨713,247,246,76,6,6⟩,.distance 4 1),
  (⟨713,248,246,76,6,6⟩,.distance 4 1),
  (⟨713,253,246,76,6,6⟩,.distance 4 1),
  (⟨713,254,246,76,6,6⟩,.distance 4 1)]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 14592 64 23756364398411326333816186154204019660505854070996782306352136091782160728345664902872687981398320558566051802783808 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part228 (i : Nat) (lo : 14592≤i) (hi : i<14656) : CachedGap i :=
  block_sound 14592 64 23756364398411326333816186154204019660505854070996782306352136091782160728345664902872687981398320558566051802783808 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
