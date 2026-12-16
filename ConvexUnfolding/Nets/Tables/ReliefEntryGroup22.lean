module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock352
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock353
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock354
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock355
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock356
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock357
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock358
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock359
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock360
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock361
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock362
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock363
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock364
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock365
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock366
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock367

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group22 (i : Nat) (lo : 22528≤i) (hi : i<23552) : EntryGap i ∨ CachedGap i := by
  by_cases pos23040 : i<23040
  ·
    by_cases pos22784 : i<22784
    ·
      by_cases pos22656 : i<22656
      ·
        by_cases pos22592 : i<22592
        ·
          exact Or.inr (EntryBlocks.part352 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part353 i (by omega) (by omega))
      ·
        by_cases pos22720 : i<22720
        ·
          exact Or.inr (EntryBlocks.part354 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part355 i (by omega) (by omega))
    ·
      by_cases pos22912 : i<22912
      ·
        by_cases pos22848 : i<22848
        ·
          exact Or.inr (EntryBlocks.part356 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part357 i (by omega) (by omega))
      ·
        by_cases pos22976 : i<22976
        ·
          exact Or.inr (EntryBlocks.part358 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part359 i (by omega) (by omega))
  ·
    by_cases pos23296 : i<23296
    ·
      by_cases pos23168 : i<23168
      ·
        by_cases pos23104 : i<23104
        ·
          exact Or.inr (EntryBlocks.part360 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part361 i (by omega) (by omega))
      ·
        by_cases pos23232 : i<23232
        ·
          exact Or.inr (EntryBlocks.part362 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part363 i (by omega) (by omega))
    ·
      by_cases pos23424 : i<23424
      ·
        by_cases pos23360 : i<23360
        ·
          exact Or.inr (EntryBlocks.part364 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part365 i (by omega) (by omega))
      ·
        by_cases pos23488 : i<23488
        ·
          exact Or.inr (EntryBlocks.part366 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part367 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
