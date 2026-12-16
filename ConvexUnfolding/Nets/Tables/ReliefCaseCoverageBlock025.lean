module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar25_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar25_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar25_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar25_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar25_04
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage25 (a : Nat) (lo : 13500≤a) (hi : a<14040) : checkCoverage a=true := by
  by_cases s13743 : a<13743
  ·
    by_cases s13680 : a<13680
    ·
      exact coverageStar25_0 a (by omega) (by omega)
    ·
      exact coverageStar25_1 a (by omega) (by omega)
  ·
    by_cases s13761 : a<13761
    ·
      exact coverageStar25_2 a (by omega) (by omega)
    ·
      by_cases s13941 : a<13941
      ·
        exact coverageStar25_3 a (by omega) (by omega)
      ·
        exact coverageStar25_4 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
