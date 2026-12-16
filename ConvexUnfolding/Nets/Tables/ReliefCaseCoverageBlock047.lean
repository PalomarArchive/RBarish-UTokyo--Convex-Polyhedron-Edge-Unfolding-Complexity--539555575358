module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar47_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar47_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar47_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar47_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar47_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar47_05
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage47 (a : Nat) (lo : 25380≤a) (hi : a<25920) : checkCoverage a=true := by
  by_cases s25584 : a<25584
  ·
    by_cases s25392 : a<25392
    ·
      exact coverageStar47_0 a (by omega) (by omega)
    ·
      by_cases s25404 : a<25404
      ·
        exact coverageStar47_1 a (by omega) (by omega)
      ·
        exact coverageStar47_2 a (by omega) (by omega)
  ·
    by_cases s25764 : a<25764
    ·
      exact coverageStar47_3 a (by omega) (by omega)
    ·
      by_cases s25809 : a<25809
      ·
        exact coverageStar47_4 a (by omega) (by omega)
      ·
        exact coverageStar47_5 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
