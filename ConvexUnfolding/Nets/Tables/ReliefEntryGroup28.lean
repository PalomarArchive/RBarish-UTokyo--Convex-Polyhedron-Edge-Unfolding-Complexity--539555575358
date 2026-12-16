module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock448
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock449
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock450
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock451
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock452
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock453
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock454
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock455
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock456
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock457
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock458
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock459
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock460
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock461
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock462
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock463

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group28 (i : Nat) (lo : 28672≤i) (hi : i<29696) : EntryGap i ∨ CachedGap i := by
  by_cases pos29184 : i<29184
  ·
    by_cases pos28928 : i<28928
    ·
      by_cases pos28800 : i<28800
      ·
        by_cases pos28736 : i<28736
        ·
          exact Or.inr (EntryBlocks.part448 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part449 i (by omega) (by omega))
      ·
        by_cases pos28864 : i<28864
        ·
          exact Or.inr (EntryBlocks.part450 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part451 i (by omega) (by omega))
    ·
      by_cases pos29056 : i<29056
      ·
        by_cases pos28992 : i<28992
        ·
          exact Or.inr (EntryBlocks.part452 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part453 i (by omega) (by omega))
      ·
        by_cases pos29120 : i<29120
        ·
          exact Or.inr (EntryBlocks.part454 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part455 i (by omega) (by omega))
  ·
    by_cases pos29440 : i<29440
    ·
      by_cases pos29312 : i<29312
      ·
        by_cases pos29248 : i<29248
        ·
          exact Or.inr (EntryBlocks.part456 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part457 i (by omega) (by omega))
      ·
        by_cases pos29376 : i<29376
        ·
          exact Or.inr (EntryBlocks.part458 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part459 i (by omega) (by omega))
    ·
      by_cases pos29568 : i<29568
      ·
        by_cases pos29504 : i<29504
        ·
          exact Or.inr (EntryBlocks.part460 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part461 i (by omega) (by omega))
      ·
        by_cases pos29632 : i<29632
        ·
          exact Or.inr (EntryBlocks.part462 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part463 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
