module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock320
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock321
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock322
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock323
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock324
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock325
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock326
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock327
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock328
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock329
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock330
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock331
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock332
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock333
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock334
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock335

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group20 (i : Nat) (lo : 20480≤i) (hi : i<21504) : EntryGap i ∨ CachedGap i := by
  by_cases pos20992 : i<20992
  ·
    by_cases pos20736 : i<20736
    ·
      by_cases pos20608 : i<20608
      ·
        by_cases pos20544 : i<20544
        ·
          exact Or.inr (EntryBlocks.part320 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part321 i (by omega) (by omega))
      ·
        by_cases pos20672 : i<20672
        ·
          exact Or.inr (EntryBlocks.part322 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part323 i (by omega) (by omega))
    ·
      by_cases pos20864 : i<20864
      ·
        by_cases pos20800 : i<20800
        ·
          exact Or.inr (EntryBlocks.part324 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part325 i (by omega) (by omega))
      ·
        by_cases pos20928 : i<20928
        ·
          exact Or.inr (EntryBlocks.part326 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part327 i (by omega) (by omega))
  ·
    by_cases pos21248 : i<21248
    ·
      by_cases pos21120 : i<21120
      ·
        by_cases pos21056 : i<21056
        ·
          exact Or.inr (EntryBlocks.part328 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part329 i (by omega) (by omega))
      ·
        by_cases pos21184 : i<21184
        ·
          exact Or.inr (EntryBlocks.part330 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part331 i (by omega) (by omega))
    ·
      by_cases pos21376 : i<21376
      ·
        by_cases pos21312 : i<21312
        ·
          exact Or.inr (EntryBlocks.part332 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part333 i (by omega) (by omega))
      ·
        by_cases pos21440 : i<21440
        ·
          exact Or.inr (EntryBlocks.part334 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part335 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
