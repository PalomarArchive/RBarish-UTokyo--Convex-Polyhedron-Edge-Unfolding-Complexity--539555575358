module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar36_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar36_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar36_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar36_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar36_04
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage36 (a : Nat) (lo : 19440≤a) (hi : a<19980) : checkCoverage a=true := by
  by_cases s19599 : a<19599
  ·
    by_cases s19581 : a<19581
    ·
      exact coverageStar36_0 a (by omega) (by omega)
    ·
      exact coverageStar36_1 a (by omega) (by omega)
  ·
    by_cases s19779 : a<19779
    ·
      exact coverageStar36_2 a (by omega) (by omega)
    ·
      by_cases s19959 : a<19959
      ·
        exact coverageStar36_3 a (by omega) (by omega)
      ·
        exact coverageStar36_4 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
