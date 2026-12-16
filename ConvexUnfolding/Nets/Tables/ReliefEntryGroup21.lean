module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock336
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock337
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock338
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock339
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock340
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock341
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock342
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock343
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock344
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock345
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock346
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock347
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock348
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock349
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock350
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock351

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group21 (i : Nat) (lo : 21504≤i) (hi : i<22528) : EntryGap i ∨ CachedGap i := by
  by_cases pos22016 : i<22016
  ·
    by_cases pos21760 : i<21760
    ·
      by_cases pos21632 : i<21632
      ·
        by_cases pos21568 : i<21568
        ·
          exact Or.inr (EntryBlocks.part336 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part337 i (by omega) (by omega))
      ·
        by_cases pos21696 : i<21696
        ·
          exact Or.inr (EntryBlocks.part338 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part339 i (by omega) (by omega))
    ·
      by_cases pos21888 : i<21888
      ·
        by_cases pos21824 : i<21824
        ·
          exact Or.inr (EntryBlocks.part340 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part341 i (by omega) (by omega))
      ·
        by_cases pos21952 : i<21952
        ·
          exact Or.inr (EntryBlocks.part342 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part343 i (by omega) (by omega))
  ·
    by_cases pos22272 : i<22272
    ·
      by_cases pos22144 : i<22144
      ·
        by_cases pos22080 : i<22080
        ·
          exact Or.inr (EntryBlocks.part344 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part345 i (by omega) (by omega))
      ·
        by_cases pos22208 : i<22208
        ·
          exact Or.inr (EntryBlocks.part346 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part347 i (by omega) (by omega))
    ·
      by_cases pos22400 : i<22400
      ·
        by_cases pos22336 : i<22336
        ·
          exact Or.inr (EntryBlocks.part348 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part349 i (by omega) (by omega))
      ·
        by_cases pos22464 : i<22464
        ·
          exact Or.inr (EntryBlocks.part350 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part351 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
