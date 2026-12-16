module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock272
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock273
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock274
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock275
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock276
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock277
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock278
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock279
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock280
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock281
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock282
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock283
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock284
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock285
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock286
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock287

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group17 (i : Nat) (lo : 17408≤i) (hi : i<18432) : EntryGap i ∨ CachedGap i := by
  by_cases pos17920 : i<17920
  ·
    by_cases pos17664 : i<17664
    ·
      by_cases pos17536 : i<17536
      ·
        by_cases pos17472 : i<17472
        ·
          exact Or.inr (EntryBlocks.part272 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part273 i (by omega) (by omega))
      ·
        by_cases pos17600 : i<17600
        ·
          exact Or.inr (EntryBlocks.part274 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part275 i (by omega) (by omega))
    ·
      by_cases pos17792 : i<17792
      ·
        by_cases pos17728 : i<17728
        ·
          exact Or.inr (EntryBlocks.part276 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part277 i (by omega) (by omega))
      ·
        by_cases pos17856 : i<17856
        ·
          exact Or.inr (EntryBlocks.part278 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part279 i (by omega) (by omega))
  ·
    by_cases pos18176 : i<18176
    ·
      by_cases pos18048 : i<18048
      ·
        by_cases pos17984 : i<17984
        ·
          exact Or.inr (EntryBlocks.part280 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part281 i (by omega) (by omega))
      ·
        by_cases pos18112 : i<18112
        ·
          exact Or.inr (EntryBlocks.part282 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part283 i (by omega) (by omega))
    ·
      by_cases pos18304 : i<18304
      ·
        by_cases pos18240 : i<18240
        ·
          exact Or.inr (EntryBlocks.part284 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part285 i (by omega) (by omega))
      ·
        by_cases pos18368 : i<18368
        ·
          exact Or.inr (EntryBlocks.part286 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part287 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
