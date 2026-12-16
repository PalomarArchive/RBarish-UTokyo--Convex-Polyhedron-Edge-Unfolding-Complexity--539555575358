module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_06
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_07
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_08
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_09
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_10
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_11
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_12
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_13
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_14
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_15
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_16
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_17
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_18
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_19
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_20
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_21
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_22
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_23
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_24
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_25
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_26
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_27
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_28
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_29
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_30
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_31
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_32
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar60_33
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage60 (a : Nat) (lo : 32400≤a) (hi : a<32940) : checkCoverage a=true := by
  by_cases s32770 : a<32770
  ·
    by_cases s32448 : a<32448
    ·
      by_cases s32424 : a<32424
      ·
        by_cases s32412 : a<32412
        ·
          by_cases s32406 : a<32406
          ·
            exact coverageStar60_0 a (by omega) (by omega)
          ·
            exact coverageStar60_1 a (by omega) (by omega)
        ·
          by_cases s32418 : a<32418
          ·
            exact coverageStar60_2 a (by omega) (by omega)
          ·
            exact coverageStar60_3 a (by omega) (by omega)
      ·
        by_cases s32436 : a<32436
        ·
          by_cases s32430 : a<32430
          ·
            exact coverageStar60_4 a (by omega) (by omega)
          ·
            exact coverageStar60_5 a (by omega) (by omega)
        ·
          by_cases s32442 : a<32442
          ·
            exact coverageStar60_6 a (by omega) (by omega)
          ·
            exact coverageStar60_7 a (by omega) (by omega)
    ·
      by_cases s32583 : a<32583
      ·
        by_cases s32503 : a<32503
        ·
          by_cases s32460 : a<32460
          ·
            exact coverageStar60_8 a (by omega) (by omega)
          ·
            exact coverageStar60_9 a (by omega) (by omega)
        ·
          by_cases s32547 : a<32547
          ·
            exact coverageStar60_10 a (by omega) (by omega)
          ·
            exact coverageStar60_11 a (by omega) (by omega)
      ·
        by_cases s32667 : a<32667
        ·
          by_cases s32616 : a<32616
          ·
            exact coverageStar60_12 a (by omega) (by omega)
          ·
            exact coverageStar60_13 a (by omega) (by omega)
        ·
          by_cases s32715 : a<32715
          ·
            exact coverageStar60_14 a (by omega) (by omega)
          ·
            by_cases s32763 : a<32763
            ·
              exact coverageStar60_15 a (by omega) (by omega)
            ·
              exact coverageStar60_16 a (by omega) (by omega)
  ·
    by_cases s32844 : a<32844
    ·
      by_cases s32808 : a<32808
      ·
        by_cases s32782 : a<32782
        ·
          by_cases s32775 : a<32775
          ·
            exact coverageStar60_17 a (by omega) (by omega)
          ·
            exact coverageStar60_18 a (by omega) (by omega)
        ·
          by_cases s32802 : a<32802
          ·
            exact coverageStar60_19 a (by omega) (by omega)
          ·
            exact coverageStar60_20 a (by omega) (by omega)
      ·
        by_cases s32826 : a<32826
        ·
          by_cases s32817 : a<32817
          ·
            exact coverageStar60_21 a (by omega) (by omega)
          ·
            exact coverageStar60_22 a (by omega) (by omega)
        ·
          by_cases s32835 : a<32835
          ·
            exact coverageStar60_23 a (by omega) (by omega)
          ·
            exact coverageStar60_24 a (by omega) (by omega)
    ·
      by_cases s32868 : a<32868
      ·
        by_cases s32856 : a<32856
        ·
          by_cases s32850 : a<32850
          ·
            exact coverageStar60_25 a (by omega) (by omega)
          ·
            exact coverageStar60_26 a (by omega) (by omega)
        ·
          by_cases s32862 : a<32862
          ·
            exact coverageStar60_27 a (by omega) (by omega)
          ·
            exact coverageStar60_28 a (by omega) (by omega)
      ·
        by_cases s32880 : a<32880
        ·
          by_cases s32874 : a<32874
          ·
            exact coverageStar60_29 a (by omega) (by omega)
          ·
            exact coverageStar60_30 a (by omega) (by omega)
        ·
          by_cases s32892 : a<32892
          ·
            exact coverageStar60_31 a (by omega) (by omega)
          ·
            by_cases s32935 : a<32935
            ·
              exact coverageStar60_32 a (by omega) (by omega)
            ·
              exact coverageStar60_33 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
