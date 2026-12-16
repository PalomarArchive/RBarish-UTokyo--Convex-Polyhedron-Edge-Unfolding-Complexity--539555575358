module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar27_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar27_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar27_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar27_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar27_04
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage27 (a : Nat) (lo : 14580≤a) (hi : a<15120) : checkCoverage a=true := by
  by_cases s14940 : a<14940
  ·
    by_cases s14760 : a<14760
    ·
      exact coverageStar27_0 a (by omega) (by omega)
    ·
      exact coverageStar27_1 a (by omega) (by omega)
  ·
    by_cases s14979 : a<14979
    ·
      exact coverageStar27_2 a (by omega) (by omega)
    ·
      by_cases s14997 : a<14997
      ·
        exact coverageStar27_3 a (by omega) (by omega)
      ·
        exact coverageStar27_4 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
