module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar26_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar26_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar26_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar26_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar26_04
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage26 (a : Nat) (lo : 14040≤a) (hi : a<14580) : checkCoverage a=true := by
  by_cases s14208 : a<14208
  ·
    by_cases s14190 : a<14190
    ·
      exact coverageStar26_0 a (by omega) (by omega)
    ·
      exact coverageStar26_1 a (by omega) (by omega)
  ·
    by_cases s14388 : a<14388
    ·
      exact coverageStar26_2 a (by omega) (by omega)
    ·
      by_cases s14568 : a<14568
      ·
        exact coverageStar26_3 a (by omega) (by omega)
      ·
        exact coverageStar26_4 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
