module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock160
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock161
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock162
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock163
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock164
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock165
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock166
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock167
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock168
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock169
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock170
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock171
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock172
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock173
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock174
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock175

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group10 (i : Nat) (lo : 10240≤i) (hi : i<11264) : EntryGap i ∨ CachedGap i := by
  by_cases pos10752 : i<10752
  ·
    by_cases pos10496 : i<10496
    ·
      by_cases pos10368 : i<10368
      ·
        by_cases pos10304 : i<10304
        ·
          exact Or.inr (EntryBlocks.part160 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part161 i (by omega) (by omega))
      ·
        by_cases pos10432 : i<10432
        ·
          exact Or.inr (EntryBlocks.part162 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part163 i (by omega) (by omega))
    ·
      by_cases pos10624 : i<10624
      ·
        by_cases pos10560 : i<10560
        ·
          exact Or.inr (EntryBlocks.part164 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part165 i (by omega) (by omega))
      ·
        by_cases pos10688 : i<10688
        ·
          exact Or.inr (EntryBlocks.part166 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part167 i (by omega) (by omega))
  ·
    by_cases pos11008 : i<11008
    ·
      by_cases pos10880 : i<10880
      ·
        by_cases pos10816 : i<10816
        ·
          exact Or.inr (EntryBlocks.part168 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part169 i (by omega) (by omega))
      ·
        by_cases pos10944 : i<10944
        ·
          exact Or.inr (EntryBlocks.part170 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part171 i (by omega) (by omega))
    ·
      by_cases pos11136 : i<11136
      ·
        by_cases pos11072 : i<11072
        ·
          exact Or.inr (EntryBlocks.part172 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part173 i (by omega) (by omega))
      ·
        by_cases pos11200 : i<11200
        ·
          exact Or.inr (EntryBlocks.part174 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part175 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
