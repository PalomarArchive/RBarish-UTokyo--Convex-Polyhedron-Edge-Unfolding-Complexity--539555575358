module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar58_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar58_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar58_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar58_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar58_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar58_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar58_06
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar58_07
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage58 (a : Nat) (lo : 31320≤a) (hi : a<31860) : checkCoverage a=true := by
  by_cases s31575 : a<31575
  ·
    by_cases s31551 : a<31551
    ·
      by_cases s31500 : a<31500
      ·
        exact coverageStar58_0 a (by omega) (by omega)
      ·
        exact coverageStar58_1 a (by omega) (by omega)
    ·
      by_cases s31563 : a<31563
      ·
        exact coverageStar58_2 a (by omega) (by omega)
      ·
        exact coverageStar58_3 a (by omega) (by omega)
  ·
    by_cases s31614 : a<31614
    ·
      by_cases s31587 : a<31587
      ·
        exact coverageStar58_4 a (by omega) (by omega)
      ·
        exact coverageStar58_5 a (by omega) (by omega)
    ·
      by_cases s31794 : a<31794
      ·
        exact coverageStar58_6 a (by omega) (by omega)
      ·
        exact coverageStar58_7 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
