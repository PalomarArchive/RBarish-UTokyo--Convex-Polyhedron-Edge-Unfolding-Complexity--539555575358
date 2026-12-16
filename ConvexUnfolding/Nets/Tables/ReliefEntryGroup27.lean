module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock432
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock433
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock434
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock435
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock436
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock437
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock438
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock439
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock440
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock441
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock442
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock443
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock444
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock445
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock446
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock447

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group27 (i : Nat) (lo : 27648≤i) (hi : i<28672) : EntryGap i ∨ CachedGap i := by
  by_cases pos28160 : i<28160
  ·
    by_cases pos27904 : i<27904
    ·
      by_cases pos27776 : i<27776
      ·
        by_cases pos27712 : i<27712
        ·
          exact Or.inr (EntryBlocks.part432 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part433 i (by omega) (by omega))
      ·
        by_cases pos27840 : i<27840
        ·
          exact Or.inr (EntryBlocks.part434 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part435 i (by omega) (by omega))
    ·
      by_cases pos28032 : i<28032
      ·
        by_cases pos27968 : i<27968
        ·
          exact Or.inr (EntryBlocks.part436 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part437 i (by omega) (by omega))
      ·
        by_cases pos28096 : i<28096
        ·
          exact Or.inr (EntryBlocks.part438 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part439 i (by omega) (by omega))
  ·
    by_cases pos28416 : i<28416
    ·
      by_cases pos28288 : i<28288
      ·
        by_cases pos28224 : i<28224
        ·
          exact Or.inr (EntryBlocks.part440 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part441 i (by omega) (by omega))
      ·
        by_cases pos28352 : i<28352
        ·
          exact Or.inr (EntryBlocks.part442 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part443 i (by omega) (by omega))
    ·
      by_cases pos28544 : i<28544
      ·
        by_cases pos28480 : i<28480
        ·
          exact Or.inr (EntryBlocks.part444 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part445 i (by omega) (by omega))
      ·
        by_cases pos28608 : i<28608
        ·
          exact Or.inr (EntryBlocks.part446 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part447 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
