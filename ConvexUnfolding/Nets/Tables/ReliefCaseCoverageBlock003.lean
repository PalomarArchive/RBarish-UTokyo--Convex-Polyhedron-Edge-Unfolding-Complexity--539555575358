module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_06
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_07
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_08
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_09
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar03_10
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage3 (a : Nat) (lo : 1620≤a) (hi : a<2160) : checkCoverage a=true := by
  by_cases s1761 : a<1761
  ·
    by_cases s1725 : a<1725
    ·
      by_cases s1713 : a<1713
      ·
        exact coverageStar3_0 a (by omega) (by omega)
      ·
        exact coverageStar3_1 a (by omega) (by omega)
    ·
      by_cases s1737 : a<1737
      ·
        exact coverageStar3_2 a (by omega) (by omega)
      ·
        by_cases s1749 : a<1749
        ·
          exact coverageStar3_3 a (by omega) (by omega)
        ·
          exact coverageStar3_4 a (by omega) (by omega)
  ·
    by_cases s1965 : a<1965
    ·
      by_cases s1773 : a<1773
      ·
        exact coverageStar3_5 a (by omega) (by omega)
      ·
        by_cases s1785 : a<1785
        ·
          exact coverageStar3_6 a (by omega) (by omega)
        ·
          exact coverageStar3_7 a (by omega) (by omega)
    ·
      by_cases s2109 : a<2109
      ·
        exact coverageStar3_8 a (by omega) (by omega)
      ·
        by_cases s2121 : a<2121
        ·
          exact coverageStar3_9 a (by omega) (by omega)
        ·
          exact coverageStar3_10 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
