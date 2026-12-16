module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock368
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock369
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock370
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock371
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock372
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock373
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock374
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock375
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock376
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock377
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock378
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock379
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock380
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock381
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock382
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock383

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group23 (i : Nat) (lo : 23552≤i) (hi : i<24576) : EntryGap i ∨ CachedGap i := by
  by_cases pos24064 : i<24064
  ·
    by_cases pos23808 : i<23808
    ·
      by_cases pos23680 : i<23680
      ·
        by_cases pos23616 : i<23616
        ·
          exact Or.inr (EntryBlocks.part368 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part369 i (by omega) (by omega))
      ·
        by_cases pos23744 : i<23744
        ·
          exact Or.inr (EntryBlocks.part370 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part371 i (by omega) (by omega))
    ·
      by_cases pos23936 : i<23936
      ·
        by_cases pos23872 : i<23872
        ·
          exact Or.inr (EntryBlocks.part372 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part373 i (by omega) (by omega))
      ·
        by_cases pos24000 : i<24000
        ·
          exact Or.inr (EntryBlocks.part374 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part375 i (by omega) (by omega))
  ·
    by_cases pos24320 : i<24320
    ·
      by_cases pos24192 : i<24192
      ·
        by_cases pos24128 : i<24128
        ·
          exact Or.inr (EntryBlocks.part376 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part377 i (by omega) (by omega))
      ·
        by_cases pos24256 : i<24256
        ·
          exact Or.inr (EntryBlocks.part378 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part379 i (by omega) (by omega))
    ·
      by_cases pos24448 : i<24448
      ·
        by_cases pos24384 : i<24384
        ·
          exact Or.inr (EntryBlocks.part380 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part381 i (by omega) (by omega))
      ·
        by_cases pos24512 : i<24512
        ·
          exact Or.inr (EntryBlocks.part382 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part383 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
