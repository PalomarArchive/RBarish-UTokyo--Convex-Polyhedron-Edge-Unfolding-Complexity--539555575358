module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock400
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock401
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock402
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock403
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock404
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock405
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock406
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock407
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock408
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock409
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock410
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock411
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock412
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock413
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock414
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock415

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group25 (i : Nat) (lo : 25600≤i) (hi : i<26624) : EntryGap i ∨ CachedGap i := by
  by_cases pos26112 : i<26112
  ·
    by_cases pos25856 : i<25856
    ·
      by_cases pos25728 : i<25728
      ·
        by_cases pos25664 : i<25664
        ·
          exact Or.inr (EntryBlocks.part400 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part401 i (by omega) (by omega))
      ·
        by_cases pos25792 : i<25792
        ·
          exact Or.inr (EntryBlocks.part402 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part403 i (by omega) (by omega))
    ·
      by_cases pos25984 : i<25984
      ·
        by_cases pos25920 : i<25920
        ·
          exact Or.inr (EntryBlocks.part404 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part405 i (by omega) (by omega))
      ·
        by_cases pos26048 : i<26048
        ·
          exact Or.inr (EntryBlocks.part406 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part407 i (by omega) (by omega))
  ·
    by_cases pos26368 : i<26368
    ·
      by_cases pos26240 : i<26240
      ·
        by_cases pos26176 : i<26176
        ·
          exact Or.inr (EntryBlocks.part408 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part409 i (by omega) (by omega))
      ·
        by_cases pos26304 : i<26304
        ·
          exact Or.inr (EntryBlocks.part410 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part411 i (by omega) (by omega))
    ·
      by_cases pos26496 : i<26496
      ·
        by_cases pos26432 : i<26432
        ·
          exact Or.inr (EntryBlocks.part412 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part413 i (by omega) (by omega))
      ·
        by_cases pos26560 : i<26560
        ·
          exact Or.inr (EntryBlocks.part414 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part415 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
