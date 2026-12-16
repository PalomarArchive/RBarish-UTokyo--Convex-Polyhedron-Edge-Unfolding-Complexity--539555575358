module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock000
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock001
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock002
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock003
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock004
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock005
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock006
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock007
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock008
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock009
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock010
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock011
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock012
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock013
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock014
public import ConvexUnfolding.Nets.Tables.ReliefEntryBlock015

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representative contact checks on a consecutive range of indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
open ConvexUnfolding.SectionK.WindingGap

theorem group0 (i : Nat) (lo : 0≤i) (hi : i<1024) : EntryGap i ∨ CachedGap i := by
  by_cases pos512 : i<512
  ·
    by_cases pos256 : i<256
    ·
      by_cases pos128 : i<128
      ·
        by_cases pos64 : i<64
        ·
          exact Or.inl (EntryBlocks.part000 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part001 i (by omega) (by omega))
      ·
        by_cases pos192 : i<192
        ·
          exact Or.inr (EntryBlocks.part002 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part003 i (by omega) (by omega))
    ·
      by_cases pos384 : i<384
      ·
        by_cases pos320 : i<320
        ·
          exact Or.inr (EntryBlocks.part004 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part005 i (by omega) (by omega))
      ·
        by_cases pos448 : i<448
        ·
          exact Or.inr (EntryBlocks.part006 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part007 i (by omega) (by omega))
  ·
    by_cases pos768 : i<768
    ·
      by_cases pos640 : i<640
      ·
        by_cases pos576 : i<576
        ·
          exact Or.inr (EntryBlocks.part008 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part009 i (by omega) (by omega))
      ·
        by_cases pos704 : i<704
        ·
          exact Or.inr (EntryBlocks.part010 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part011 i (by omega) (by omega))
    ·
      by_cases pos896 : i<896
      ·
        by_cases pos832 : i<832
        ·
          exact Or.inr (EntryBlocks.part012 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part013 i (by omega) (by omega))
      ·
        by_cases pos960 : i<960
        ·
          exact Or.inr (EntryBlocks.part014 i (by omega) (by omega))
        ·
          exact Or.inr (EntryBlocks.part015 i (by omega) (by omega))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryGroups
