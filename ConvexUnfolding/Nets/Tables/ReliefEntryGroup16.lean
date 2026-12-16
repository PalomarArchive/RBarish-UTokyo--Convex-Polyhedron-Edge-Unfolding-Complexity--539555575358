module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock256
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock257
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock258
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock259
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock260
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock261
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock262
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock263
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock264
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock265
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock266
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock267
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock268
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock269
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock270
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock271

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group16 (i : Nat) (lo : 16384≤i) (hi : i<17408) : EntryGap i ∨ CachedGap i := by
  by_cases pos16896 : i<16896
  ·
    by_cases pos16640 : i<16640
    ·
      by_cases pos16512 : i<16512
      ·
        by_cases pos16448 : i<16448
        ·
          exact Or.inr (EntryBlocks.part256 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part257 i (by omega) (by omega))
      ·
        by_cases pos16576 : i<16576
        ·
          exact Or.inr (EntryBlocks.part258 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part259 i (by omega) (by omega))
    ·
      by_cases pos16768 : i<16768
      ·
        by_cases pos16704 : i<16704
        ·
          exact Or.inr (EntryBlocks.part260 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part261 i (by omega) (by omega))
      ·
        by_cases pos16832 : i<16832
        ·
          exact Or.inr (EntryBlocks.part262 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part263 i (by omega) (by omega))
  ·
    by_cases pos17152 : i<17152
    ·
      by_cases pos17024 : i<17024
      ·
        by_cases pos16960 : i<16960
        ·
          exact Or.inr (EntryBlocks.part264 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part265 i (by omega) (by omega))
      ·
        by_cases pos17088 : i<17088
        ·
          exact Or.inr (EntryBlocks.part266 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part267 i (by omega) (by omega))
    ·
      by_cases pos17280 : i<17280
      ·
        by_cases pos17216 : i<17216
        ·
          exact Or.inr (EntryBlocks.part268 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part269 i (by omega) (by omega))
      ·
        by_cases pos17344 : i<17344
        ·
          exact Or.inr (EntryBlocks.part270 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part271 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
