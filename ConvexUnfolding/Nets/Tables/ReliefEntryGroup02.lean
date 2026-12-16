module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock032
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock033
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock034
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock035
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock036
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock037
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock038
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock039
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock040
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock041
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock042
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock043
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock044
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock045
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock046
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock047

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group2 (i : Nat) (lo : 2048≤i) (hi : i<3072) : EntryGap i ∨ CachedGap i := by
  by_cases pos2560 : i<2560
  ·
    by_cases pos2304 : i<2304
    ·
      by_cases pos2176 : i<2176
      ·
        by_cases pos2112 : i<2112
        ·
          exact Or.inr (EntryBlocks.part032 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part033 i (by omega) (by omega))
      ·
        by_cases pos2240 : i<2240
        ·
          exact Or.inr (EntryBlocks.part034 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part035 i (by omega) (by omega))
    ·
      by_cases pos2432 : i<2432
      ·
        by_cases pos2368 : i<2368
        ·
          exact Or.inr (EntryBlocks.part036 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part037 i (by omega) (by omega))
      ·
        by_cases pos2496 : i<2496
        ·
          exact Or.inr (EntryBlocks.part038 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part039 i (by omega) (by omega))
  ·
    by_cases pos2816 : i<2816
    ·
      by_cases pos2688 : i<2688
      ·
        by_cases pos2624 : i<2624
        ·
          exact Or.inr (EntryBlocks.part040 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part041 i (by omega) (by omega))
      ·
        by_cases pos2752 : i<2752
        ·
          exact Or.inr (EntryBlocks.part042 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part043 i (by omega) (by omega))
    ·
      by_cases pos2944 : i<2944
      ·
        by_cases pos2880 : i<2880
        ·
          exact Or.inr (EntryBlocks.part044 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part045 i (by omega) (by omega))
      ·
        by_cases pos3008 : i<3008
        ·
          exact Or.inr (EntryBlocks.part046 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part047 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
