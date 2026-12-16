module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar43_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar43_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar43_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar43_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar43_04
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage43 (a : Nat) (lo : 23220≤a) (hi : a<23760) : checkCoverage a=true := by
  by_cases s23343 : a<23343
  ·
    by_cases s23325 : a<23325
    ·
      exact coverageStar43_0 a (by omega) (by omega)
    ·
      exact coverageStar43_1 a (by omega) (by omega)
  ·
    by_cases s23523 : a<23523
    ·
      exact coverageStar43_2 a (by omega) (by omega)
    ·
      by_cases s23703 : a<23703
      ·
        exact coverageStar43_3 a (by omega) (by omega)
      ·
        exact coverageStar43_4 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
