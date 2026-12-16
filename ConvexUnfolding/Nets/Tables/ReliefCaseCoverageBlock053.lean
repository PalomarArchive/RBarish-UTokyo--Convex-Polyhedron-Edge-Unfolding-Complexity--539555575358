module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar53_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar53_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar53_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar53_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar53_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar53_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar53_06
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage53 (a : Nat) (lo : 28620≤a) (hi : a<29160) : checkCoverage a=true := by
  by_cases s28734 : a<28734
  ·
    by_cases s28710 : a<28710
    ·
      exact coverageStar53_0 a (by omega) (by omega)
    ·
      by_cases s28722 : a<28722
      ·
        exact coverageStar53_1 a (by omega) (by omega)
      ·
        exact coverageStar53_2 a (by omega) (by omega)
  ·
    by_cases s28926 : a<28926
    ·
      by_cases s28746 : a<28746
      ·
        exact coverageStar53_3 a (by omega) (by omega)
      ·
        exact coverageStar53_4 a (by omega) (by omega)
    ·
      by_cases s29106 : a<29106
      ·
        exact coverageStar53_5 a (by omega) (by omega)
      ·
        exact coverageStar53_6 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
