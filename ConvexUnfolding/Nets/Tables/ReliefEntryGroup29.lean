module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock464
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock465
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock466
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock467
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock468
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock469
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock470
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock471
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock472
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock473
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock474
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock475
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock476
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock477
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock478
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock479

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group29 (i : Nat) (lo : 29696≤i) (hi : i<30720) : EntryGap i ∨ CachedGap i := by
  by_cases pos30208 : i<30208
  ·
    by_cases pos29952 : i<29952
    ·
      by_cases pos29824 : i<29824
      ·
        by_cases pos29760 : i<29760
        ·
          exact Or.inr (EntryBlocks.part464 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part465 i (by omega) (by omega))
      ·
        by_cases pos29888 : i<29888
        ·
          exact Or.inr (EntryBlocks.part466 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part467 i (by omega) (by omega))
    ·
      by_cases pos30080 : i<30080
      ·
        by_cases pos30016 : i<30016
        ·
          exact Or.inr (EntryBlocks.part468 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part469 i (by omega) (by omega))
      ·
        by_cases pos30144 : i<30144
        ·
          exact Or.inr (EntryBlocks.part470 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part471 i (by omega) (by omega))
  ·
    by_cases pos30464 : i<30464
    ·
      by_cases pos30336 : i<30336
      ·
        by_cases pos30272 : i<30272
        ·
          exact Or.inr (EntryBlocks.part472 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part473 i (by omega) (by omega))
      ·
        by_cases pos30400 : i<30400
        ·
          exact Or.inr (EntryBlocks.part474 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part475 i (by omega) (by omega))
    ·
      by_cases pos30592 : i<30592
      ·
        by_cases pos30528 : i<30528
        ·
          exact Or.inr (EntryBlocks.part476 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part477 i (by omega) (by omega))
      ·
        by_cases pos30656 : i<30656
        ·
          exact Or.inr (EntryBlocks.part478 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part479 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
