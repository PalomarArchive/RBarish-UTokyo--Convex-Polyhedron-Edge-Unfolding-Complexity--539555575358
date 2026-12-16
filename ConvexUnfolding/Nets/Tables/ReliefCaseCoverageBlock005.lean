module
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar05_00
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar05_01
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar05_02
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar05_03
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar05_04
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar05_05
public import ConvexUnfolding.Nets.Tables.ReliefCaseStar05_06
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem checkRegionReliefCaseCoverage5 (a : Nat) (lo : 2700≤a) (hi : a<3240) : checkCoverage a=true := by
  by_cases s3003 : a<3003
  ·
    by_cases s2880 : a<2880
    ·
      exact coverageStar5_0 a (by omega) (by omega)
    ·
      by_cases s2991 : a<2991
      ·
        exact coverageStar5_1 a (by omega) (by omega)
      ·
        exact coverageStar5_2 a (by omega) (by omega)
  ·
    by_cases s3027 : a<3027
    ·
      by_cases s3015 : a<3015
      ·
        exact coverageStar5_3 a (by omega) (by omega)
      ·
        exact coverageStar5_4 a (by omega) (by omega)
    ·
      by_cases s3207 : a<3207
      ·
        exact coverageStar5_5 a (by omega) (by omega)
      ·
        exact coverageStar5_6 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
