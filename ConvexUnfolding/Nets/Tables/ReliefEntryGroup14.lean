module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock224
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock225
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock226
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock227
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock228
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock229
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock230
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock231
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock232
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock233
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock234
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock235
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock236
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock237
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock238
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock239

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group14 (i : Nat) (lo : 14336≤i) (hi : i<15360) : EntryGap i ∨ CachedGap i := by
  by_cases pos14848 : i<14848
  ·
    by_cases pos14592 : i<14592
    ·
      by_cases pos14464 : i<14464
      ·
        by_cases pos14400 : i<14400
        ·
          exact Or.inr (EntryBlocks.part224 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part225 i (by omega) (by omega))
      ·
        by_cases pos14528 : i<14528
        ·
          exact Or.inr (EntryBlocks.part226 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part227 i (by omega) (by omega))
    ·
      by_cases pos14720 : i<14720
      ·
        by_cases pos14656 : i<14656
        ·
          exact Or.inr (EntryBlocks.part228 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part229 i (by omega) (by omega))
      ·
        by_cases pos14784 : i<14784
        ·
          exact Or.inr (EntryBlocks.part230 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part231 i (by omega) (by omega))
  ·
    by_cases pos15104 : i<15104
    ·
      by_cases pos14976 : i<14976
      ·
        by_cases pos14912 : i<14912
        ·
          exact Or.inr (EntryBlocks.part232 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part233 i (by omega) (by omega))
      ·
        by_cases pos15040 : i<15040
        ·
          exact Or.inr (EntryBlocks.part234 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part235 i (by omega) (by omega))
    ·
      by_cases pos15232 : i<15232
      ·
        by_cases pos15168 : i<15168
        ·
          exact Or.inr (EntryBlocks.part236 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part237 i (by omega) (by omega))
      ·
        by_cases pos15296 : i<15296
        ·
          exact Or.inr (EntryBlocks.part238 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part239 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
