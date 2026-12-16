module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar13_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar13_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar13_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar13_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar13_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar13_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar13_06
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage13 (a : Nat) (lo : 7020≤a) (hi : a<7560) : checkCoverage a=true := by
  by_cases s7134 : a<7134
  ·
    by_cases s7110 : a<7110
    ·
      exact coverageStar13_0 a (by omega) (by omega)
    ·
      by_cases s7122 : a<7122
      ·
        exact coverageStar13_1 a (by omega) (by omega)
      ·
        exact coverageStar13_2 a (by omega) (by omega)
  ·
    by_cases s7494 : a<7494
    ·
      by_cases s7314 : a<7314
      ·
        exact coverageStar13_3 a (by omega) (by omega)
      ·
        exact coverageStar13_4 a (by omega) (by omega)
    ·
      by_cases s7506 : a<7506
      ·
        exact coverageStar13_5 a (by omega) (by omega)
      ·
        exact coverageStar13_6 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
