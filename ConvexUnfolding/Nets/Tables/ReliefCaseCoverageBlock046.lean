module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar46_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar46_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar46_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar46_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar46_04
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage46 (a : Nat) (lo : 24840≤a) (hi : a<25380) : checkCoverage a=true := by
  by_cases s25200 : a<25200
  ·
    by_cases s25020 : a<25020
    ·
      exact coverageStar46_0 a (by omega) (by omega)
    ·
      exact coverageStar46_1 a (by omega) (by omega)
  ·
    by_cases s25341 : a<25341
    ·
      exact coverageStar46_2 a (by omega) (by omega)
    ·
      by_cases s25368 : a<25368
      ·
        exact coverageStar46_3 a (by omega) (by omega)
      ·
        exact coverageStar46_4 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
