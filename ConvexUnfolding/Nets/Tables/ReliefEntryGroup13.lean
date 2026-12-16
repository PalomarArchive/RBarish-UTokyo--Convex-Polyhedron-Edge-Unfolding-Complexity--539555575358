module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock208
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock209
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock210
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock211
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock212
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock213
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock214
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock215
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock216
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock217
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock218
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock219
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock220
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock221
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock222
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock223

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group13 (i : Nat) (lo : 13312≤i) (hi : i<14336) : EntryGap i ∨ CachedGap i := by
  by_cases pos13824 : i<13824
  ·
    by_cases pos13568 : i<13568
    ·
      by_cases pos13440 : i<13440
      ·
        by_cases pos13376 : i<13376
        ·
          exact Or.inr (EntryBlocks.part208 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part209 i (by omega) (by omega))
      ·
        by_cases pos13504 : i<13504
        ·
          exact Or.inr (EntryBlocks.part210 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part211 i (by omega) (by omega))
    ·
      by_cases pos13696 : i<13696
      ·
        by_cases pos13632 : i<13632
        ·
          exact Or.inr (EntryBlocks.part212 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part213 i (by omega) (by omega))
      ·
        by_cases pos13760 : i<13760
        ·
          exact Or.inr (EntryBlocks.part214 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part215 i (by omega) (by omega))
  ·
    by_cases pos14080 : i<14080
    ·
      by_cases pos13952 : i<13952
      ·
        by_cases pos13888 : i<13888
        ·
          exact Or.inr (EntryBlocks.part216 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part217 i (by omega) (by omega))
      ·
        by_cases pos14016 : i<14016
        ·
          exact Or.inr (EntryBlocks.part218 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part219 i (by omega) (by omega))
    ·
      by_cases pos14208 : i<14208
      ·
        by_cases pos14144 : i<14144
        ·
          exact Or.inr (EntryBlocks.part220 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part221 i (by omega) (by omega))
      ·
        by_cases pos14272 : i<14272
        ·
          exact Or.inr (EntryBlocks.part222 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part223 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
