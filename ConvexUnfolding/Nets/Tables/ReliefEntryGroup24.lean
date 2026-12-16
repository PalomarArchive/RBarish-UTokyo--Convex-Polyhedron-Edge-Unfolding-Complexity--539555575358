module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock384
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock385
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock386
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock387
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock388
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock389
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock390
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock391
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock392
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock393
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock394
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock395
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock396
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock397
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock398
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock399

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group24 (i : Nat) (lo : 24576≤i) (hi : i<25600) : EntryGap i ∨ CachedGap i := by
  by_cases pos25088 : i<25088
  ·
    by_cases pos24832 : i<24832
    ·
      by_cases pos24704 : i<24704
      ·
        by_cases pos24640 : i<24640
        ·
          exact Or.inr (EntryBlocks.part384 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part385 i (by omega) (by omega))
      ·
        by_cases pos24768 : i<24768
        ·
          exact Or.inr (EntryBlocks.part386 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part387 i (by omega) (by omega))
    ·
      by_cases pos24960 : i<24960
      ·
        by_cases pos24896 : i<24896
        ·
          exact Or.inr (EntryBlocks.part388 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part389 i (by omega) (by omega))
      ·
        by_cases pos25024 : i<25024
        ·
          exact Or.inr (EntryBlocks.part390 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part391 i (by omega) (by omega))
  ·
    by_cases pos25344 : i<25344
    ·
      by_cases pos25216 : i<25216
      ·
        by_cases pos25152 : i<25152
        ·
          exact Or.inr (EntryBlocks.part392 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part393 i (by omega) (by omega))
      ·
        by_cases pos25280 : i<25280
        ·
          exact Or.inr (EntryBlocks.part394 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part395 i (by omega) (by omega))
    ·
      by_cases pos25472 : i<25472
      ·
        by_cases pos25408 : i<25408
        ·
          exact Or.inr (EntryBlocks.part396 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part397 i (by omega) (by omega))
      ·
        by_cases pos25536 : i<25536
        ·
          exact Or.inr (EntryBlocks.part398 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part399 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
