module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar49_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar49_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar49_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar49_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar49_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar49_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar49_06
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar49_07
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage49 (a : Nat) (lo : 26460≤a) (hi : a<27000) : checkCoverage a=true := by
  by_cases s26607 : a<26607
  ·
    by_cases s26583 : a<26583
    ·
      by_cases s26571 : a<26571
      ·
        exact coverageStar49_0 a (by omega) (by omega)
      ·
        exact coverageStar49_1 a (by omega) (by omega)
    ·
      by_cases s26595 : a<26595
      ·
        exact coverageStar49_2 a (by omega) (by omega)
      ·
        exact coverageStar49_3 a (by omega) (by omega)
  ·
    by_cases s26643 : a<26643
    ·
      by_cases s26625 : a<26625
      ·
        exact coverageStar49_4 a (by omega) (by omega)
      ·
        exact coverageStar49_5 a (by omega) (by omega)
    ·
      by_cases s26823 : a<26823
      ·
        exact coverageStar49_6 a (by omega) (by omega)
      ·
        exact coverageStar49_7 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
