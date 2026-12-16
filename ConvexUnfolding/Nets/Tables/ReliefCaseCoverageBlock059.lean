module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_06
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_07
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_08
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_09
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_10
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_11
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_12
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_13
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar59_14
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage59 (a : Nat) (lo : 31860≤a) (hi : a<32400) : checkCoverage a=true := by
  by_cases s32034 : a<32034
  ·
    by_cases s31986 : a<31986
    ·
      by_cases s31962 : a<31962
      ·
        exact coverageStar59_0 a (by omega) (by omega)
      ·
        by_cases s31974 : a<31974
        ·
          exact coverageStar59_1 a (by omega) (by omega)
        ·
          exact coverageStar59_2 a (by omega) (by omega)
    ·
      by_cases s32010 : a<32010
      ·
        by_cases s31998 : a<31998
        ·
          exact coverageStar59_3 a (by omega) (by omega)
        ·
          exact coverageStar59_4 a (by omega) (by omega)
      ·
        by_cases s32022 : a<32022
        ·
          exact coverageStar59_5 a (by omega) (by omega)
        ·
          exact coverageStar59_6 a (by omega) (by omega)
  ·
    by_cases s32376 : a<32376
    ·
      by_cases s32356 : a<32356
      ·
        by_cases s32214 : a<32214
        ·
          exact coverageStar59_7 a (by omega) (by omega)
        ·
          exact coverageStar59_8 a (by omega) (by omega)
      ·
        by_cases s32371 : a<32371
        ·
          exact coverageStar59_9 a (by omega) (by omega)
        ·
          exact coverageStar59_10 a (by omega) (by omega)
    ·
      by_cases s32388 : a<32388
      ·
        by_cases s32382 : a<32382
        ·
          exact coverageStar59_11 a (by omega) (by omega)
        ·
          exact coverageStar59_12 a (by omega) (by omega)
      ·
        by_cases s32394 : a<32394
        ·
          exact coverageStar59_13 a (by omega) (by omega)
        ·
          exact coverageStar59_14 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
