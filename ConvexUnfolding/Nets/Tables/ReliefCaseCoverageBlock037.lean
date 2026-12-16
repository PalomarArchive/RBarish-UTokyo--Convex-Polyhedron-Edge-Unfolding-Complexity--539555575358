module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar37_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar37_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar37_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar37_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar37_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar37_05
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage37 (a : Nat) (lo : 19980≤a) (hi : a<20520) : checkCoverage a=true := by
  by_cases s20367 : a<20367
  ·
    by_cases s20160 : a<20160
    ·
      exact coverageStar37_0 a (by omega) (by omega)
    ·
      by_cases s20340 : a<20340
      ·
        exact coverageStar37_1 a (by omega) (by omega)
      ·
        exact coverageStar37_2 a (by omega) (by omega)
  ·
    by_cases s20385 : a<20385
    ·
      exact coverageStar37_3 a (by omega) (by omega)
    ·
      by_cases s20409 : a<20409
      ·
        exact coverageStar37_4 a (by omega) (by omega)
      ·
        exact coverageStar37_5 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
