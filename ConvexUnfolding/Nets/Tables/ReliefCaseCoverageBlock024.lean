module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar24_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar24_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar24_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar24_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar24_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar24_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar24_06
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage24 (a : Nat) (lo : 12960≤a) (hi : a<13500) : checkCoverage a=true := by
  by_cases s13338 : a<13338
  ·
    by_cases s13140 : a<13140
    ·
      exact coverageStar24_0 a (by omega) (by omega)
    ·
      by_cases s13320 : a<13320
      ·
        exact coverageStar24_1 a (by omega) (by omega)
      ·
        exact coverageStar24_2 a (by omega) (by omega)
  ·
    by_cases s13374 : a<13374
    ·
      by_cases s13356 : a<13356
      ·
        exact coverageStar24_3 a (by omega) (by omega)
      ·
        exact coverageStar24_4 a (by omega) (by omega)
    ·
      by_cases s13392 : a<13392
      ·
        exact coverageStar24_5 a (by omega) (by omega)
      ·
        exact coverageStar24_6 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
