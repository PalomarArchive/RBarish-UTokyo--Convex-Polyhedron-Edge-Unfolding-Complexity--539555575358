module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar34_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar34_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar34_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar34_03
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage34 (a : Nat) (lo : 18360≤a) (hi : a<18900) : checkCoverage a=true := by
  by_cases s18720 : a<18720
  ·
    by_cases s18540 : a<18540
    ·
      exact coverageStar34_0 a (by omega) (by omega)
    ·
      exact coverageStar34_1 a (by omega) (by omega)
  ·
    by_cases s18738 : a<18738
    ·
      exact coverageStar34_2 a (by omega) (by omega)
    ·
      exact coverageStar34_3 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
