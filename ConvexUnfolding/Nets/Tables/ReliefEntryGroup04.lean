module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock064
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock065
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock066
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock067
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock068
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock069
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock070
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock071
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock072
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock073
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock074
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock075
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock076
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock077
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock078
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock079

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group4 (i : Nat) (lo : 4096≤i) (hi : i<5120) : EntryGap i ∨ CachedGap i := by
  by_cases pos4608 : i<4608
  ·
    by_cases pos4352 : i<4352
    ·
      by_cases pos4224 : i<4224
      ·
        by_cases pos4160 : i<4160
        ·
          exact Or.inr (EntryBlocks.part064 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part065 i (by omega) (by omega))
      ·
        by_cases pos4288 : i<4288
        ·
          exact Or.inr (EntryBlocks.part066 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part067 i (by omega) (by omega))
    ·
      by_cases pos4480 : i<4480
      ·
        by_cases pos4416 : i<4416
        ·
          exact Or.inr (EntryBlocks.part068 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part069 i (by omega) (by omega))
      ·
        by_cases pos4544 : i<4544
        ·
          exact Or.inr (EntryBlocks.part070 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part071 i (by omega) (by omega))
  ·
    by_cases pos4864 : i<4864
    ·
      by_cases pos4736 : i<4736
      ·
        by_cases pos4672 : i<4672
        ·
          exact Or.inr (EntryBlocks.part072 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part073 i (by omega) (by omega))
      ·
        by_cases pos4800 : i<4800
        ·
          exact Or.inr (EntryBlocks.part074 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part075 i (by omega) (by omega))
    ·
      by_cases pos4992 : i<4992
      ·
        by_cases pos4928 : i<4928
        ·
          exact Or.inr (EntryBlocks.part076 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part077 i (by omega) (by omega))
      ·
        by_cases pos5056 : i<5056
        ·
          exact Or.inr (EntryBlocks.part078 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part079 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
