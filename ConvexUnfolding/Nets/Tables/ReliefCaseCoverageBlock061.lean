module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_06
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_07
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_08
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_09
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_10
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_11
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_12
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_13
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_14
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_15
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_16
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_17
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_18
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_19
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_20
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar61_21
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage61 (a : Nat) (lo : 32940≤a) (hi : a<33480) : checkCoverage a=true := by
  by_cases s33240 : a<33240
  ·
    by_cases s33154 : a<33154
    ·
      by_cases s33018 : a<33018
      ·
        by_cases s32982 : a<32982
        ·
          exact coverageStar61_0 a (by omega) (by omega)
        ·
          exact coverageStar61_1 a (by omega) (by omega)
      ·
        by_cases s33054 : a<33054
        ·
          exact coverageStar61_2 a (by omega) (by omega)
        ·
          by_cases s33102 : a<33102
          ·
            exact coverageStar61_3 a (by omega) (by omega)
          ·
            exact coverageStar61_4 a (by omega) (by omega)
    ·
      by_cases s33208 : a<33208
      ·
        by_cases s33194 : a<33194
        ·
          exact coverageStar61_5 a (by omega) (by omega)
        ·
          by_cases s33198 : a<33198
          ·
            exact coverageStar61_6 a (by omega) (by omega)
          ·
            exact coverageStar61_7 a (by omega) (by omega)
      ·
        by_cases s33222 : a<33222
        ·
          exact coverageStar61_8 a (by omega) (by omega)
        ·
          by_cases s33234 : a<33234
          ·
            exact coverageStar61_9 a (by omega) (by omega)
          ·
            exact coverageStar61_10 a (by omega) (by omega)
  ·
    by_cases s33275 : a<33275
    ·
      by_cases s33252 : a<33252
      ·
        by_cases s33246 : a<33246
        ·
          exact coverageStar61_11 a (by omega) (by omega)
        ·
          exact coverageStar61_12 a (by omega) (by omega)
      ·
        by_cases s33258 : a<33258
        ·
          exact coverageStar61_13 a (by omega) (by omega)
        ·
          by_cases s33264 : a<33264
          ·
            exact coverageStar61_14 a (by omega) (by omega)
          ·
            exact coverageStar61_15 a (by omega) (by omega)
    ·
      by_cases s33379 : a<33379
      ·
        by_cases s33299 : a<33299
        ·
          exact coverageStar61_16 a (by omega) (by omega)
        ·
          by_cases s33331 : a<33331
          ·
            exact coverageStar61_17 a (by omega) (by omega)
          ·
            exact coverageStar61_18 a (by omega) (by omega)
      ·
        by_cases s33421 : a<33421
        ·
          exact coverageStar61_19 a (by omega) (by omega)
        ·
          by_cases s33454 : a<33454
          ·
            exact coverageStar61_20 a (by omega) (by omega)
          ·
            exact coverageStar61_21 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
