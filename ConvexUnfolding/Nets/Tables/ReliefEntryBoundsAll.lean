module
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock000
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock001
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock002
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock003
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock004
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock005
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock006
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock007
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock008
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock009
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock010
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock011
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock012
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock013
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock014
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock015
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock016
public import ConvexUnfolding.Nets.Tables.ReliefEntryBoundsBlock017
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefentrybounds_valid (a : Nat) (h : a<32174) : entryShape a=true := by
  by_cases s16200 : a<16200
  ·
    by_cases s7200 : a<7200
    ·
      by_cases s3600 : a<3600
      ·
        by_cases s1800 : a<1800
        ·
          exact checkRegionReliefEntryBounds0 a (by omega) (by omega)
        ·
          exact checkRegionReliefEntryBounds1 a (by omega) (by omega)
      ·
        by_cases s5400 : a<5400
        ·
          exact checkRegionReliefEntryBounds2 a (by omega) (by omega)
        ·
          exact checkRegionReliefEntryBounds3 a (by omega) (by omega)
    ·
      by_cases s10800 : a<10800
      ·
        by_cases s9000 : a<9000
        ·
          exact checkRegionReliefEntryBounds4 a (by omega) (by omega)
        ·
          exact checkRegionReliefEntryBounds5 a (by omega) (by omega)
      ·
        by_cases s12600 : a<12600
        ·
          exact checkRegionReliefEntryBounds6 a (by omega) (by omega)
        ·
          by_cases s14400 : a<14400
          ·
            exact checkRegionReliefEntryBounds7 a (by omega) (by omega)
          ·
            exact checkRegionReliefEntryBounds8 a (by omega) (by omega)
  ·
    by_cases s23400 : a<23400
    ·
      by_cases s19800 : a<19800
      ·
        by_cases s18000 : a<18000
        ·
          exact checkRegionReliefEntryBounds9 a (by omega) (by omega)
        ·
          exact checkRegionReliefEntryBounds10 a (by omega) (by omega)
      ·
        by_cases s21600 : a<21600
        ·
          exact checkRegionReliefEntryBounds11 a (by omega) (by omega)
        ·
          exact checkRegionReliefEntryBounds12 a (by omega) (by omega)
    ·
      by_cases s27000 : a<27000
      ·
        by_cases s25200 : a<25200
        ·
          exact checkRegionReliefEntryBounds13 a (by omega) (by omega)
        ·
          exact checkRegionReliefEntryBounds14 a (by omega) (by omega)
      ·
        by_cases s28800 : a<28800
        ·
          exact checkRegionReliefEntryBounds15 a (by omega) (by omega)
        ·
          by_cases s30600 : a<30600
          ·
            exact checkRegionReliefEntryBounds16 a (by omega) (by omega)
          ·
            exact checkRegionReliefEntryBounds17 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
