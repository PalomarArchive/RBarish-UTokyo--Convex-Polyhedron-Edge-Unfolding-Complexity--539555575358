module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock176
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock177
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock178
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock179
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock180
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock181
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock182
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock183
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock184
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock185
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock186
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock187
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock188
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock189
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock190
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock191

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group11 (i : Nat) (lo : 11264≤i) (hi : i<12288) : EntryGap i ∨ CachedGap i := by
  by_cases pos11776 : i<11776
  ·
    by_cases pos11520 : i<11520
    ·
      by_cases pos11392 : i<11392
      ·
        by_cases pos11328 : i<11328
        ·
          exact Or.inr (EntryBlocks.part176 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part177 i (by omega) (by omega))
      ·
        by_cases pos11456 : i<11456
        ·
          exact Or.inr (EntryBlocks.part178 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part179 i (by omega) (by omega))
    ·
      by_cases pos11648 : i<11648
      ·
        by_cases pos11584 : i<11584
        ·
          exact Or.inr (EntryBlocks.part180 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part181 i (by omega) (by omega))
      ·
        by_cases pos11712 : i<11712
        ·
          exact Or.inr (EntryBlocks.part182 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part183 i (by omega) (by omega))
  ·
    by_cases pos12032 : i<12032
    ·
      by_cases pos11904 : i<11904
      ·
        by_cases pos11840 : i<11840
        ·
          exact Or.inr (EntryBlocks.part184 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part185 i (by omega) (by omega))
      ·
        by_cases pos11968 : i<11968
        ·
          exact Or.inr (EntryBlocks.part186 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part187 i (by omega) (by omega))
    ·
      by_cases pos12160 : i<12160
      ·
        by_cases pos12096 : i<12096
        ·
          exact Or.inr (EntryBlocks.part188 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part189 i (by omega) (by omega))
      ·
        by_cases pos12224 : i<12224
        ·
          exact Or.inr (EntryBlocks.part190 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part191 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
