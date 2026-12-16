module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar15_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar15_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar15_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar15_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar15_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar15_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar15_06
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar15_07
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar15_08
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage15 (a : Nat) (lo : 8100≤a) (hi : a<8640) : checkCoverage a=true := by
  by_cases s8379 : a<8379
  ·
    by_cases s8343 : a<8343
    ·
      by_cases s8280 : a<8280
      ·
        exact coverageStar15_0 a (by omega) (by omega)
      ·
        exact coverageStar15_1 a (by omega) (by omega)
    ·
      by_cases s8361 : a<8361
      ·
        exact coverageStar15_2 a (by omega) (by omega)
      ·
        exact coverageStar15_3 a (by omega) (by omega)
  ·
    by_cases s8403 : a<8403
    ·
      by_cases s8391 : a<8391
      ·
        exact coverageStar15_4 a (by omega) (by omega)
      ·
        exact coverageStar15_5 a (by omega) (by omega)
    ·
      by_cases s8415 : a<8415
      ·
        exact coverageStar15_6 a (by omega) (by omega)
      ·
        by_cases s8595 : a<8595
        ·
          exact coverageStar15_7 a (by omega) (by omega)
        ·
          exact coverageStar15_8 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
