module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar48_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar48_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar48_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar48_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar48_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar48_05
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage48 (a : Nat) (lo : 25920≤a) (hi : a<26460) : checkCoverage a=true := by
  by_cases s26178 : a<26178
  ·
    by_cases s26100 : a<26100
    ·
      exact coverageStar48_0 a (by omega) (by omega)
    ·
      by_cases s26166 : a<26166
      ·
        exact coverageStar48_1 a (by omega) (by omega)
      ·
        exact coverageStar48_2 a (by omega) (by omega)
  ·
    by_cases s26190 : a<26190
    ·
      exact coverageStar48_3 a (by omega) (by omega)
    ·
      by_cases s26370 : a<26370
      ·
        exact coverageStar48_4 a (by omega) (by omega)
      ·
        exact coverageStar48_5 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
