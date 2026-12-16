module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar09_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar09_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar09_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar09_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar09_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar09_05
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage9 (a : Nat) (lo : 4860≤a) (hi : a<5400) : checkCoverage a=true := by
  by_cases s5067 : a<5067
  ·
    by_cases s5040 : a<5040
    ·
      exact coverageStar9_0 a (by omega) (by omega)
    ·
      by_cases s5055 : a<5055
      ·
        exact coverageStar9_1 a (by omega) (by omega)
      ·
        exact coverageStar9_2 a (by omega) (by omega)
  ·
    by_cases s5079 : a<5079
    ·
      exact coverageStar9_3 a (by omega) (by omega)
    ·
      by_cases s5259 : a<5259
      ·
        exact coverageStar9_4 a (by omega) (by omega)
      ·
        exact coverageStar9_5 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
