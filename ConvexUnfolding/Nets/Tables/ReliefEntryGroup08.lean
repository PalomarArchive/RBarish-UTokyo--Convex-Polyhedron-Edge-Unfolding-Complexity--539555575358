module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock128
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock129
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock130
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock131
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock132
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock133
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock134
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock135
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock136
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock137
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock138
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock139
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock140
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock141
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock142
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock143

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group8 (i : Nat) (lo : 8192≤i) (hi : i<9216) : EntryGap i ∨ CachedGap i := by
  by_cases pos8704 : i<8704
  ·
    by_cases pos8448 : i<8448
    ·
      by_cases pos8320 : i<8320
      ·
        by_cases pos8256 : i<8256
        ·
          exact Or.inr (EntryBlocks.part128 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part129 i (by omega) (by omega))
      ·
        by_cases pos8384 : i<8384
        ·
          exact Or.inr (EntryBlocks.part130 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part131 i (by omega) (by omega))
    ·
      by_cases pos8576 : i<8576
      ·
        by_cases pos8512 : i<8512
        ·
          exact Or.inr (EntryBlocks.part132 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part133 i (by omega) (by omega))
      ·
        by_cases pos8640 : i<8640
        ·
          exact Or.inr (EntryBlocks.part134 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part135 i (by omega) (by omega))
  ·
    by_cases pos8960 : i<8960
    ·
      by_cases pos8832 : i<8832
      ·
        by_cases pos8768 : i<8768
        ·
          exact Or.inr (EntryBlocks.part136 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part137 i (by omega) (by omega))
      ·
        by_cases pos8896 : i<8896
        ·
          exact Or.inr (EntryBlocks.part138 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part139 i (by omega) (by omega))
    ·
      by_cases pos9088 : i<9088
      ·
        by_cases pos9024 : i<9024
        ·
          exact Or.inr (EntryBlocks.part140 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part141 i (by omega) (by omega))
      ·
        by_cases pos9152 : i<9152
        ·
          exact Or.inr (EntryBlocks.part142 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part143 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
