module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock112
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock113
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock114
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock115
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock116
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock117
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock118
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock119
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock120
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock121
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock122
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock123
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock124
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock125
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock126
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock127

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group7 (i : Nat) (lo : 7168≤i) (hi : i<8192) : EntryGap i ∨ CachedGap i := by
  by_cases pos7680 : i<7680
  ·
    by_cases pos7424 : i<7424
    ·
      by_cases pos7296 : i<7296
      ·
        by_cases pos7232 : i<7232
        ·
          exact Or.inr (EntryBlocks.part112 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part113 i (by omega) (by omega))
      ·
        by_cases pos7360 : i<7360
        ·
          exact Or.inr (EntryBlocks.part114 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part115 i (by omega) (by omega))
    ·
      by_cases pos7552 : i<7552
      ·
        by_cases pos7488 : i<7488
        ·
          exact Or.inr (EntryBlocks.part116 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part117 i (by omega) (by omega))
      ·
        by_cases pos7616 : i<7616
        ·
          exact Or.inr (EntryBlocks.part118 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part119 i (by omega) (by omega))
  ·
    by_cases pos7936 : i<7936
    ·
      by_cases pos7808 : i<7808
      ·
        by_cases pos7744 : i<7744
        ·
          exact Or.inr (EntryBlocks.part120 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part121 i (by omega) (by omega))
      ·
        by_cases pos7872 : i<7872
        ·
          exact Or.inr (EntryBlocks.part122 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part123 i (by omega) (by omega))
    ·
      by_cases pos8064 : i<8064
      ·
        by_cases pos8000 : i<8000
        ·
          exact Or.inr (EntryBlocks.part124 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part125 i (by omega) (by omega))
      ·
        by_cases pos8128 : i<8128
        ·
          exact Or.inr (EntryBlocks.part126 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part127 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
