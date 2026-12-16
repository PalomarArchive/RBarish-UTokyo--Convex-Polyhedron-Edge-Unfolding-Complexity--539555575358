module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock080
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock081
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock082
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock083
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock084
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock085
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock086
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock087
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock088
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock089
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock090
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock091
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock092
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock093
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock094
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock095

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group5 (i : Nat) (lo : 5120≤i) (hi : i<6144) : EntryGap i ∨ CachedGap i := by
  by_cases pos5632 : i<5632
  ·
    by_cases pos5376 : i<5376
    ·
      by_cases pos5248 : i<5248
      ·
        by_cases pos5184 : i<5184
        ·
          exact Or.inr (EntryBlocks.part080 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part081 i (by omega) (by omega))
      ·
        by_cases pos5312 : i<5312
        ·
          exact Or.inr (EntryBlocks.part082 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part083 i (by omega) (by omega))
    ·
      by_cases pos5504 : i<5504
      ·
        by_cases pos5440 : i<5440
        ·
          exact Or.inr (EntryBlocks.part084 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part085 i (by omega) (by omega))
      ·
        by_cases pos5568 : i<5568
        ·
          exact Or.inr (EntryBlocks.part086 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part087 i (by omega) (by omega))
  ·
    by_cases pos5888 : i<5888
    ·
      by_cases pos5760 : i<5760
      ·
        by_cases pos5696 : i<5696
        ·
          exact Or.inr (EntryBlocks.part088 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part089 i (by omega) (by omega))
      ·
        by_cases pos5824 : i<5824
        ·
          exact Or.inr (EntryBlocks.part090 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part091 i (by omega) (by omega))
    ·
      by_cases pos6016 : i<6016
      ·
        by_cases pos5952 : i<5952
        ·
          exact Or.inr (EntryBlocks.part092 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part093 i (by omega) (by omega))
      ·
        by_cases pos6080 : i<6080
        ·
          exact Or.inr (EntryBlocks.part094 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part095 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
