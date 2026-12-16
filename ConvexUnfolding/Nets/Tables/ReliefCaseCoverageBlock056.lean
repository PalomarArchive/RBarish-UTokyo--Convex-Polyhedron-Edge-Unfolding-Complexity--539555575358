module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar56_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar56_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar56_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar56_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar56_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar56_05
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage56 (a : Nat) (lo : 30240≤a) (hi : a<30780) : checkCoverage a=true := by
  by_cases s30696 : a<30696
  ·
    by_cases s30336 : a<30336
    ·
      exact coverageStar56_0 a (by omega) (by omega)
    ·
      by_cases s30516 : a<30516
      ·
        exact coverageStar56_1 a (by omega) (by omega)
      ·
        exact coverageStar56_2 a (by omega) (by omega)
  ·
    by_cases s30717 : a<30717
    ·
      exact coverageStar56_3 a (by omega) (by omega)
    ·
      by_cases s30768 : a<30768
      ·
        exact coverageStar56_4 a (by omega) (by omega)
      ·
        exact coverageStar56_5 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
