module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_06
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_07
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_08
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_09
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_10
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_11
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_12
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_13
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_14
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_15
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_16
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_17
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_18
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_19
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_20
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_21
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_22
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_23
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar62_24
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage62 (a : Nat) (lo : 33480≤a) (hi : a<34020) : checkCoverage a=true := by
  by_cases s33687 : a<33687
  ·
    by_cases s33651 : a<33651
    ·
      by_cases s33623 : a<33623
      ·
        by_cases s33531 : a<33531
        ·
          exact coverageStar62_0 a (by omega) (by omega)
        ·
          by_cases s33583 : a<33583
          ·
            exact coverageStar62_1 a (by omega) (by omega)
          ·
            exact coverageStar62_2 a (by omega) (by omega)
      ·
        by_cases s33642 : a<33642
        ·
          exact coverageStar62_3 a (by omega) (by omega)
        ·
          by_cases s33645 : a<33645
          ·
            exact coverageStar62_4 a (by omega) (by omega)
          ·
            exact coverageStar62_5 a (by omega) (by omega)
    ·
      by_cases s33669 : a<33669
      ·
        by_cases s33657 : a<33657
        ·
          exact coverageStar62_6 a (by omega) (by omega)
        ·
          by_cases s33663 : a<33663
          ·
            exact coverageStar62_7 a (by omega) (by omega)
          ·
            exact coverageStar62_8 a (by omega) (by omega)
      ·
        by_cases s33675 : a<33675
        ·
          exact coverageStar62_9 a (by omega) (by omega)
        ·
          by_cases s33681 : a<33681
          ·
            exact coverageStar62_10 a (by omega) (by omega)
          ·
            exact coverageStar62_11 a (by omega) (by omega)
  ·
    by_cases s33723 : a<33723
    ·
      by_cases s33705 : a<33705
      ·
        by_cases s33693 : a<33693
        ·
          exact coverageStar62_12 a (by omega) (by omega)
        ·
          by_cases s33699 : a<33699
          ·
            exact coverageStar62_13 a (by omega) (by omega)
          ·
            exact coverageStar62_14 a (by omega) (by omega)
      ·
        by_cases s33711 : a<33711
        ·
          exact coverageStar62_15 a (by omega) (by omega)
        ·
          by_cases s33717 : a<33717
          ·
            exact coverageStar62_16 a (by omega) (by omega)
          ·
            exact coverageStar62_17 a (by omega) (by omega)
    ·
      by_cases s33838 : a<33838
      ·
        by_cases s33747 : a<33747
        ·
          exact coverageStar62_18 a (by omega) (by omega)
        ·
          by_cases s33795 : a<33795
          ·
            exact coverageStar62_19 a (by omega) (by omega)
          ·
            exact coverageStar62_20 a (by omega) (by omega)
      ·
        by_cases s33912 : a<33912
        ·
          by_cases s33870 : a<33870
          ·
            exact coverageStar62_21 a (by omega) (by omega)
          ·
            exact coverageStar62_22 a (by omega) (by omega)
        ·
          by_cases s33957 : a<33957
          ·
            exact coverageStar62_23 a (by omega) (by omega)
          ·
            exact coverageStar62_24 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
