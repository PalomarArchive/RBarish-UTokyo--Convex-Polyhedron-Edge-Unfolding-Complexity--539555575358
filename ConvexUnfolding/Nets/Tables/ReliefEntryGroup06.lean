module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock096
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock097
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock098
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock099
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock100
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock101
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock102
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock103
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock104
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock105
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock106
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock107
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock108
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock109
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock110
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock111

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group6 (i : Nat) (lo : 6144≤i) (hi : i<7168) : EntryGap i ∨ CachedGap i := by
  by_cases pos6656 : i<6656
  ·
    by_cases pos6400 : i<6400
    ·
      by_cases pos6272 : i<6272
      ·
        by_cases pos6208 : i<6208
        ·
          exact Or.inr (EntryBlocks.part096 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part097 i (by omega) (by omega))
      ·
        by_cases pos6336 : i<6336
        ·
          exact Or.inr (EntryBlocks.part098 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part099 i (by omega) (by omega))
    ·
      by_cases pos6528 : i<6528
      ·
        by_cases pos6464 : i<6464
        ·
          exact Or.inr (EntryBlocks.part100 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part101 i (by omega) (by omega))
      ·
        by_cases pos6592 : i<6592
        ·
          exact Or.inr (EntryBlocks.part102 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part103 i (by omega) (by omega))
  ·
    by_cases pos6912 : i<6912
    ·
      by_cases pos6784 : i<6784
      ·
        by_cases pos6720 : i<6720
        ·
          exact Or.inr (EntryBlocks.part104 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part105 i (by omega) (by omega))
      ·
        by_cases pos6848 : i<6848
        ·
          exact Or.inr (EntryBlocks.part106 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part107 i (by omega) (by omega))
    ·
      by_cases pos7040 : i<7040
      ·
        by_cases pos6976 : i<6976
        ·
          exact Or.inr (EntryBlocks.part108 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part109 i (by omega) (by omega))
      ·
        by_cases pos7104 : i<7104
        ·
          exact Or.inr (EntryBlocks.part110 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part111 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
