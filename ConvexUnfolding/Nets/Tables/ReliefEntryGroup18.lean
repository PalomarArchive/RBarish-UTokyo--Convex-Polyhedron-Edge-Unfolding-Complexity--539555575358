module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock288
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock289
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock290
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock291
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock292
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock293
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock294
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock295
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock296
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock297
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock298
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock299
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock300
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock301
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock302
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock303

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group18 (i : Nat) (lo : 18432≤i) (hi : i<19456) : EntryGap i ∨ CachedGap i := by
  by_cases pos18944 : i<18944
  ·
    by_cases pos18688 : i<18688
    ·
      by_cases pos18560 : i<18560
      ·
        by_cases pos18496 : i<18496
        ·
          exact Or.inr (EntryBlocks.part288 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part289 i (by omega) (by omega))
      ·
        by_cases pos18624 : i<18624
        ·
          exact Or.inr (EntryBlocks.part290 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part291 i (by omega) (by omega))
    ·
      by_cases pos18816 : i<18816
      ·
        by_cases pos18752 : i<18752
        ·
          exact Or.inr (EntryBlocks.part292 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part293 i (by omega) (by omega))
      ·
        by_cases pos18880 : i<18880
        ·
          exact Or.inr (EntryBlocks.part294 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part295 i (by omega) (by omega))
  ·
    by_cases pos19200 : i<19200
    ·
      by_cases pos19072 : i<19072
      ·
        by_cases pos19008 : i<19008
        ·
          exact Or.inr (EntryBlocks.part296 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part297 i (by omega) (by omega))
      ·
        by_cases pos19136 : i<19136
        ·
          exact Or.inr (EntryBlocks.part298 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part299 i (by omega) (by omega))
    ·
      by_cases pos19328 : i<19328
      ·
        by_cases pos19264 : i<19264
        ·
          exact Or.inr (EntryBlocks.part300 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part301 i (by omega) (by omega))
      ·
        by_cases pos19392 : i<19392
        ·
          exact Or.inr (EntryBlocks.part302 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part303 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
