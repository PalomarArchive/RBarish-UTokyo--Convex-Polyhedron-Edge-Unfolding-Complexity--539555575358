module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock048
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock049
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock050
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock051
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock052
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock053
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock054
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock055
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock056
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock057
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock058
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock059
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock060
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock061
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock062
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock063

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group3 (i : Nat) (lo : 3072≤i) (hi : i<4096) : EntryGap i ∨ CachedGap i := by
  by_cases pos3584 : i<3584
  ·
    by_cases pos3328 : i<3328
    ·
      by_cases pos3200 : i<3200
      ·
        by_cases pos3136 : i<3136
        ·
          exact Or.inr (EntryBlocks.part048 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part049 i (by omega) (by omega))
      ·
        by_cases pos3264 : i<3264
        ·
          exact Or.inr (EntryBlocks.part050 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part051 i (by omega) (by omega))
    ·
      by_cases pos3456 : i<3456
      ·
        by_cases pos3392 : i<3392
        ·
          exact Or.inr (EntryBlocks.part052 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part053 i (by omega) (by omega))
      ·
        by_cases pos3520 : i<3520
        ·
          exact Or.inr (EntryBlocks.part054 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part055 i (by omega) (by omega))
  ·
    by_cases pos3840 : i<3840
    ·
      by_cases pos3712 : i<3712
      ·
        by_cases pos3648 : i<3648
        ·
          exact Or.inr (EntryBlocks.part056 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part057 i (by omega) (by omega))
      ·
        by_cases pos3776 : i<3776
        ·
          exact Or.inr (EntryBlocks.part058 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part059 i (by omega) (by omega))
    ·
      by_cases pos3968 : i<3968
      ·
        by_cases pos3904 : i<3904
        ·
          exact Or.inr (EntryBlocks.part060 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part061 i (by omega) (by omega))
      ·
        by_cases pos4032 : i<4032
        ·
          exact Or.inr (EntryBlocks.part062 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part063 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
