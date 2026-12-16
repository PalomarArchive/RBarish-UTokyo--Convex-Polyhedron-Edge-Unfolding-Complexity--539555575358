module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock496
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock497
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock498
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock499
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock500
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock501
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock502

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group31 (i : Nat) (lo : 31744≤i) (hi : i<32174) : EntryGap i ∨ CachedGap i := by
  by_cases pos31936 : i<31936
  ·
    by_cases pos31808 : i<31808
    ·
      exact Or.inr (EntryBlocks.part496 i (by omega) (by omega))
    ·
      by_cases pos31872 : i<31872
      ·
        exact Or.inr (EntryBlocks.part497 i (by omega) (by omega))
      ·
        exact Or.inr (EntryBlocks.part498 i (by omega) (by omega))
  ·
    by_cases pos32064 : i<32064
    ·
      by_cases pos32000 : i<32000
      ·
        exact Or.inr (EntryBlocks.part499 i (by omega) (by omega))
      ·
        exact Or.inr (EntryBlocks.part500 i (by omega) (by omega))
    ·
      by_cases pos32128 : i<32128
      ·
        exact Or.inr (EntryBlocks.part501 i (by omega) (by omega))
      ·
        exact Or.inr (EntryBlocks.part502 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
