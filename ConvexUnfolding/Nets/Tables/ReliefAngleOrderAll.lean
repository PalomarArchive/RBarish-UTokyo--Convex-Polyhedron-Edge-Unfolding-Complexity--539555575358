module
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock000
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock001
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock002
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock003
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock004
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock005
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock006
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock007
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock008
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock009
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock010
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock011
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock012
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock013
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock014
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock015
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock016
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock017
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock018
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock019
public import ConvexUnfolding.Nets.Tables.ReliefAngleOrderBlock020
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefangleorder_valid (a : Nat) (h : a<8819) : numericOrderCheck a=true := by
  by_cases s4200 : a<4200
  ·
    by_cases s2100 : a<2100
    ·
      by_cases s840 : a<840
      ·
        by_cases s420 : a<420
        ·
          exact checkRegionReliefAngleOrder0 a (by omega) (by omega)
        ·
          exact checkRegionReliefAngleOrder1 a (by omega) (by omega)
      ·
        by_cases s1260 : a<1260
        ·
          exact checkRegionReliefAngleOrder2 a (by omega) (by omega)
        ·
          by_cases s1680 : a<1680
          ·
            exact checkRegionReliefAngleOrder3 a (by omega) (by omega)
          ·
            exact checkRegionReliefAngleOrder4 a (by omega) (by omega)
    ·
      by_cases s2940 : a<2940
      ·
        by_cases s2520 : a<2520
        ·
          exact checkRegionReliefAngleOrder5 a (by omega) (by omega)
        ·
          exact checkRegionReliefAngleOrder6 a (by omega) (by omega)
      ·
        by_cases s3360 : a<3360
        ·
          exact checkRegionReliefAngleOrder7 a (by omega) (by omega)
        ·
          by_cases s3780 : a<3780
          ·
            exact checkRegionReliefAngleOrder8 a (by omega) (by omega)
          ·
            exact checkRegionReliefAngleOrder9 a (by omega) (by omega)
  ·
    by_cases s6300 : a<6300
    ·
      by_cases s5040 : a<5040
      ·
        by_cases s4620 : a<4620
        ·
          exact checkRegionReliefAngleOrder10 a (by omega) (by omega)
        ·
          exact checkRegionReliefAngleOrder11 a (by omega) (by omega)
      ·
        by_cases s5460 : a<5460
        ·
          exact checkRegionReliefAngleOrder12 a (by omega) (by omega)
        ·
          by_cases s5880 : a<5880
          ·
            exact checkRegionReliefAngleOrder13 a (by omega) (by omega)
          ·
            exact checkRegionReliefAngleOrder14 a (by omega) (by omega)
    ·
      by_cases s7560 : a<7560
      ·
        by_cases s6720 : a<6720
        ·
          exact checkRegionReliefAngleOrder15 a (by omega) (by omega)
        ·
          by_cases s7140 : a<7140
          ·
            exact checkRegionReliefAngleOrder16 a (by omega) (by omega)
          ·
            exact checkRegionReliefAngleOrder17 a (by omega) (by omega)
      ·
        by_cases s7980 : a<7980
        ·
          exact checkRegionReliefAngleOrder18 a (by omega) (by omega)
        ·
          by_cases s8400 : a<8400
          ·
            exact checkRegionReliefAngleOrder19 a (by omega) (by omega)
          ·
            exact checkRegionReliefAngleOrder20 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
