module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock192
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock193
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock194
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock195
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock196
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock197
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock198
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock199
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock200
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock201
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock202
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock203
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock204
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock205
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock206
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock207

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group12 (i : Nat) (lo : 12288≤i) (hi : i<13312) : EntryGap i ∨ CachedGap i := by
  by_cases pos12800 : i<12800
  ·
    by_cases pos12544 : i<12544
    ·
      by_cases pos12416 : i<12416
      ·
        by_cases pos12352 : i<12352
        ·
          exact Or.inr (EntryBlocks.part192 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part193 i (by omega) (by omega))
      ·
        by_cases pos12480 : i<12480
        ·
          exact Or.inr (EntryBlocks.part194 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part195 i (by omega) (by omega))
    ·
      by_cases pos12672 : i<12672
      ·
        by_cases pos12608 : i<12608
        ·
          exact Or.inr (EntryBlocks.part196 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part197 i (by omega) (by omega))
      ·
        by_cases pos12736 : i<12736
        ·
          exact Or.inr (EntryBlocks.part198 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part199 i (by omega) (by omega))
  ·
    by_cases pos13056 : i<13056
    ·
      by_cases pos12928 : i<12928
      ·
        by_cases pos12864 : i<12864
        ·
          exact Or.inr (EntryBlocks.part200 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part201 i (by omega) (by omega))
      ·
        by_cases pos12992 : i<12992
        ·
          exact Or.inr (EntryBlocks.part202 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part203 i (by omega) (by omega))
    ·
      by_cases pos13184 : i<13184
      ·
        by_cases pos13120 : i<13120
        ·
          exact Or.inr (EntryBlocks.part204 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part205 i (by omega) (by omega))
      ·
        by_cases pos13248 : i<13248
        ·
          exact Or.inr (EntryBlocks.part206 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part207 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
