module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock240
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock241
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock242
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock243
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock244
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock245
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock246
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock247
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock248
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock249
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock250
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock251
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock252
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock253
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock254
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock255

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group15 (i : Nat) (lo : 15360≤i) (hi : i<16384) : EntryGap i ∨ CachedGap i := by
  by_cases pos15872 : i<15872
  ·
    by_cases pos15616 : i<15616
    ·
      by_cases pos15488 : i<15488
      ·
        by_cases pos15424 : i<15424
        ·
          exact Or.inr (EntryBlocks.part240 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part241 i (by omega) (by omega))
      ·
        by_cases pos15552 : i<15552
        ·
          exact Or.inr (EntryBlocks.part242 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part243 i (by omega) (by omega))
    ·
      by_cases pos15744 : i<15744
      ·
        by_cases pos15680 : i<15680
        ·
          exact Or.inr (EntryBlocks.part244 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part245 i (by omega) (by omega))
      ·
        by_cases pos15808 : i<15808
        ·
          exact Or.inr (EntryBlocks.part246 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part247 i (by omega) (by omega))
  ·
    by_cases pos16128 : i<16128
    ·
      by_cases pos16000 : i<16000
      ·
        by_cases pos15936 : i<15936
        ·
          exact Or.inr (EntryBlocks.part248 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part249 i (by omega) (by omega))
      ·
        by_cases pos16064 : i<16064
        ·
          exact Or.inr (EntryBlocks.part250 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part251 i (by omega) (by omega))
    ·
      by_cases pos16256 : i<16256
      ·
        by_cases pos16192 : i<16192
        ·
          exact Or.inr (EntryBlocks.part252 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part253 i (by omega) (by omega))
      ·
        by_cases pos16320 : i<16320
        ·
          exact Or.inr (EntryBlocks.part254 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part255 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
