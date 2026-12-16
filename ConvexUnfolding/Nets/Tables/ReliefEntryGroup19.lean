module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock304
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock305
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock306
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock307
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock308
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock309
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock310
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock311
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock312
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock313
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock314
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock315
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock316
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock317
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock318
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock319

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group19 (i : Nat) (lo : 19456≤i) (hi : i<20480) : EntryGap i ∨ CachedGap i := by
  by_cases pos19968 : i<19968
  ·
    by_cases pos19712 : i<19712
    ·
      by_cases pos19584 : i<19584
      ·
        by_cases pos19520 : i<19520
        ·
          exact Or.inr (EntryBlocks.part304 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part305 i (by omega) (by omega))
      ·
        by_cases pos19648 : i<19648
        ·
          exact Or.inr (EntryBlocks.part306 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part307 i (by omega) (by omega))
    ·
      by_cases pos19840 : i<19840
      ·
        by_cases pos19776 : i<19776
        ·
          exact Or.inr (EntryBlocks.part308 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part309 i (by omega) (by omega))
      ·
        by_cases pos19904 : i<19904
        ·
          exact Or.inr (EntryBlocks.part310 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part311 i (by omega) (by omega))
  ·
    by_cases pos20224 : i<20224
    ·
      by_cases pos20096 : i<20096
      ·
        by_cases pos20032 : i<20032
        ·
          exact Or.inr (EntryBlocks.part312 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part313 i (by omega) (by omega))
      ·
        by_cases pos20160 : i<20160
        ·
          exact Or.inr (EntryBlocks.part314 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part315 i (by omega) (by omega))
    ·
      by_cases pos20352 : i<20352
      ·
        by_cases pos20288 : i<20288
        ·
          exact Or.inr (EntryBlocks.part316 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part317 i (by omega) (by omega))
      ·
        by_cases pos20416 : i<20416
        ·
          exact Or.inr (EntryBlocks.part318 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part319 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
