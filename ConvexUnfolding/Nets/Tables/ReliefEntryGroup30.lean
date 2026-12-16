module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock480
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock481
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock482
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock483
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock484
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock485
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock486
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock487
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock488
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock489
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock490
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock491
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock492
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock493
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock494
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock495

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group30 (i : Nat) (lo : 30720≤i) (hi : i<31744) : EntryGap i ∨ CachedGap i := by
  by_cases pos31232 : i<31232
  ·
    by_cases pos30976 : i<30976
    ·
      by_cases pos30848 : i<30848
      ·
        by_cases pos30784 : i<30784
        ·
          exact Or.inr (EntryBlocks.part480 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part481 i (by omega) (by omega))
      ·
        by_cases pos30912 : i<30912
        ·
          exact Or.inr (EntryBlocks.part482 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part483 i (by omega) (by omega))
    ·
      by_cases pos31104 : i<31104
      ·
        by_cases pos31040 : i<31040
        ·
          exact Or.inr (EntryBlocks.part484 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part485 i (by omega) (by omega))
      ·
        by_cases pos31168 : i<31168
        ·
          exact Or.inr (EntryBlocks.part486 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part487 i (by omega) (by omega))
  ·
    by_cases pos31488 : i<31488
    ·
      by_cases pos31360 : i<31360
      ·
        by_cases pos31296 : i<31296
        ·
          exact Or.inr (EntryBlocks.part488 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part489 i (by omega) (by omega))
      ·
        by_cases pos31424 : i<31424
        ·
          exact Or.inr (EntryBlocks.part490 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part491 i (by omega) (by omega))
    ·
      by_cases pos31616 : i<31616
      ·
        by_cases pos31552 : i<31552
        ·
          exact Or.inr (EntryBlocks.part492 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part493 i (by omega) (by omega))
      ·
        by_cases pos31680 : i<31680
        ·
          exact Or.inr (EntryBlocks.part494 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part495 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
