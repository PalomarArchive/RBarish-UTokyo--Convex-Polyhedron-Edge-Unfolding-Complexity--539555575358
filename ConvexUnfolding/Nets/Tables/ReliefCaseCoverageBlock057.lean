module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar57_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar57_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar57_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar57_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar57_04
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage57 (a : Nat) (lo : 30780≤a) (hi : a<31320) : checkCoverage a=true := by
  by_cases s30804 : a<30804
  ·
    by_cases s30792 : a<30792
    ·
      exact coverageStar57_0 a (by omega) (by omega)
    ·
      exact coverageStar57_1 a (by omega) (by omega)
  ·
    by_cases s30984 : a<30984
    ·
      exact coverageStar57_2 a (by omega) (by omega)
    ·
      by_cases s31164 : a<31164
      ·
        exact coverageStar57_3 a (by omega) (by omega)
      ·
        exact coverageStar57_4 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
