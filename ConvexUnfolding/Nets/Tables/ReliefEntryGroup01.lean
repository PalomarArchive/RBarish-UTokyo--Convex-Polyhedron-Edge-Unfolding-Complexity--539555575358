module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock016
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock017
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock018
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock019
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock020
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock021
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock022
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock023
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock024
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock025
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock026
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock027
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock028
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock029
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock030
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock031

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group1 (i : Nat) (lo : 1024≤i) (hi : i<2048) : EntryGap i ∨ CachedGap i := by
  by_cases pos1536 : i<1536
  ·
    by_cases pos1280 : i<1280
    ·
      by_cases pos1152 : i<1152
      ·
        by_cases pos1088 : i<1088
        ·
          exact Or.inr (EntryBlocks.part016 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part017 i (by omega) (by omega))
      ·
        by_cases pos1216 : i<1216
        ·
          exact Or.inr (EntryBlocks.part018 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part019 i (by omega) (by omega))
    ·
      by_cases pos1408 : i<1408
      ·
        by_cases pos1344 : i<1344
        ·
          exact Or.inr (EntryBlocks.part020 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part021 i (by omega) (by omega))
      ·
        by_cases pos1472 : i<1472
        ·
          exact Or.inr (EntryBlocks.part022 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part023 i (by omega) (by omega))
  ·
    by_cases pos1792 : i<1792
    ·
      by_cases pos1664 : i<1664
      ·
        by_cases pos1600 : i<1600
        ·
          exact Or.inr (EntryBlocks.part024 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part025 i (by omega) (by omega))
      ·
        by_cases pos1728 : i<1728
        ·
          exact Or.inr (EntryBlocks.part026 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part027 i (by omega) (by omega))
    ·
      by_cases pos1920 : i<1920
      ·
        by_cases pos1856 : i<1856
        ·
          exact Or.inr (EntryBlocks.part028 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part029 i (by omega) (by omega))
      ·
        by_cases pos1984 : i<1984
        ·
          exact Or.inr (EntryBlocks.part030 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part031 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
