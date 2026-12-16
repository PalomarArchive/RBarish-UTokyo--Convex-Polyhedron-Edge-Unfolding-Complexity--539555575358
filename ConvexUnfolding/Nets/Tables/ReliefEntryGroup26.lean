module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock416
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock417
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock418
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock419
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock420
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock421
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock422
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock423
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock424
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock425
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock426
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock427
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock428
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock429
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock430
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock431

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group26 (i : Nat) (lo : 26624≤i) (hi : i<27648) : EntryGap i ∨ CachedGap i := by
  by_cases pos27136 : i<27136
  ·
    by_cases pos26880 : i<26880
    ·
      by_cases pos26752 : i<26752
      ·
        by_cases pos26688 : i<26688
        ·
          exact Or.inr (EntryBlocks.part416 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part417 i (by omega) (by omega))
      ·
        by_cases pos26816 : i<26816
        ·
          exact Or.inr (EntryBlocks.part418 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part419 i (by omega) (by omega))
    ·
      by_cases pos27008 : i<27008
      ·
        by_cases pos26944 : i<26944
        ·
          exact Or.inr (EntryBlocks.part420 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part421 i (by omega) (by omega))
      ·
        by_cases pos27072 : i<27072
        ·
          exact Or.inr (EntryBlocks.part422 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part423 i (by omega) (by omega))
  ·
    by_cases pos27392 : i<27392
    ·
      by_cases pos27264 : i<27264
      ·
        by_cases pos27200 : i<27200
        ·
          exact Or.inr (EntryBlocks.part424 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part425 i (by omega) (by omega))
      ·
        by_cases pos27328 : i<27328
        ·
          exact Or.inr (EntryBlocks.part426 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part427 i (by omega) (by omega))
    ·
      by_cases pos27520 : i<27520
      ·
        by_cases pos27456 : i<27456
        ·
          exact Or.inr (EntryBlocks.part428 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part429 i (by omega) (by omega))
      ·
        by_cases pos27584 : i<27584
        ·
          exact Or.inr (EntryBlocks.part430 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part431 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
