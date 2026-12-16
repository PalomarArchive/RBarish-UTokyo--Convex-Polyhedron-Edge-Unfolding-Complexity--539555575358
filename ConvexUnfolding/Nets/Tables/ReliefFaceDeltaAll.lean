module
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock000
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock001
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock002
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock003
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock004
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock005
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock006
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock007
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock008
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock009
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock010
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock011
public import ConvexUnfolding.Nets.Tables.ReliefFaceDeltaBlock012
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem relieffacedelta_valid (a : Nat) (h : a<5391) : deltaCheck a=true := by
  by_cases s2520 : a<2520
  ·
    by_cases s1260 : a<1260
    ·
      by_cases s420 : a<420
      ·
        exact checkRegionReliefFaceDelta0 a (by omega) (by omega)
      ·
        by_cases s840 : a<840
        ·
          exact checkRegionReliefFaceDelta1 a (by omega) (by omega)
        ·
          exact checkRegionReliefFaceDelta2 a (by omega) (by omega)
    ·
      by_cases s1680 : a<1680
      ·
        exact checkRegionReliefFaceDelta3 a (by omega) (by omega)
      ·
        by_cases s2100 : a<2100
        ·
          exact checkRegionReliefFaceDelta4 a (by omega) (by omega)
        ·
          exact checkRegionReliefFaceDelta5 a (by omega) (by omega)
  ·
    by_cases s3780 : a<3780
    ·
      by_cases s2940 : a<2940
      ·
        exact checkRegionReliefFaceDelta6 a (by omega) (by omega)
      ·
        by_cases s3360 : a<3360
        ·
          exact checkRegionReliefFaceDelta7 a (by omega) (by omega)
        ·
          exact checkRegionReliefFaceDelta8 a (by omega) (by omega)
    ·
      by_cases s4620 : a<4620
      ·
        by_cases s4200 : a<4200
        ·
          exact checkRegionReliefFaceDelta9 a (by omega) (by omega)
        ·
          exact checkRegionReliefFaceDelta10 a (by omega) (by omega)
      ·
        by_cases s5040 : a<5040
        ·
          exact checkRegionReliefFaceDelta11 a (by omega) (by omega)
        ·
          exact checkRegionReliefFaceDelta12 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
