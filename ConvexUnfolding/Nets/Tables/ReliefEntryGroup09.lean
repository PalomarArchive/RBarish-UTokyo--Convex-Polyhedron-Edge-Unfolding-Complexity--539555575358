module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock144
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock145
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock146
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock147
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock148
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock149
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock150
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock151
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock152
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock153
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock154
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock155
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock156
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock157
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock158
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock159

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group9 (i : Nat) (lo : 9216≤i) (hi : i<10240) : EntryGap i ∨ CachedGap i := by
  by_cases pos9728 : i<9728
  ·
    by_cases pos9472 : i<9472
    ·
      by_cases pos9344 : i<9344
      ·
        by_cases pos9280 : i<9280
        ·
          exact Or.inr (EntryBlocks.part144 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part145 i (by omega) (by omega))
      ·
        by_cases pos9408 : i<9408
        ·
          exact Or.inr (EntryBlocks.part146 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part147 i (by omega) (by omega))
    ·
      by_cases pos9600 : i<9600
      ·
        by_cases pos9536 : i<9536
        ·
          exact Or.inr (EntryBlocks.part148 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part149 i (by omega) (by omega))
      ·
        by_cases pos9664 : i<9664
        ·
          exact Or.inr (EntryBlocks.part150 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part151 i (by omega) (by omega))
  ·
    by_cases pos9984 : i<9984
    ·
      by_cases pos9856 : i<9856
      ·
        by_cases pos9792 : i<9792
        ·
          exact Or.inr (EntryBlocks.part152 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part153 i (by omega) (by omega))
      ·
        by_cases pos9920 : i<9920
        ·
          exact Or.inr (EntryBlocks.part154 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part155 i (by omega) (by omega))
    ·
      by_cases pos10112 : i<10112
      ·
        by_cases pos10048 : i<10048
        ·
          exact Or.inr (EntryBlocks.part156 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part157 i (by omega) (by omega))
      ·
        by_cases pos10176 : i<10176
        ·
          exact Or.inr (EntryBlocks.part158 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part159 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
