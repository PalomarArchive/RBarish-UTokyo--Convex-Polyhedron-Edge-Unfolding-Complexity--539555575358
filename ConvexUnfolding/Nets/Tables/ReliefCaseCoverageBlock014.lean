module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar14_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar14_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar14_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar14_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar14_04
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage14 (a : Nat) (lo : 7560≤a) (hi : a<8100) : checkCoverage a=true := by
  by_cases s7920 : a<7920
  ·
    by_cases s7740 : a<7740
    ·
      exact coverageStar14_0 a (by omega) (by omega)
    ·
      exact coverageStar14_1 a (by omega) (by omega)
  ·
    by_cases s7980 : a<7980
    ·
      exact coverageStar14_2 a (by omega) (by omega)
    ·
      by_cases s7998 : a<7998
      ·
        exact coverageStar14_3 a (by omega) (by omega)
      ·
        exact coverageStar14_4 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
