module
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock000
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock001
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock002
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock003
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock004
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock005
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock006
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock007
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock008
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock009
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock010
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock011
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock012
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock013
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock014
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock015
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock016
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock017
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock018
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock019
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock020
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock021
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock022
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock023
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock024
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock025
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock026
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock027
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock028
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock029
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock030
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock031
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock032
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock033
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock034
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock035
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock036
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock037
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock038
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock039
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock040
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock041
public import ConvexUnfolding.Nets.Tables.ReliefTagBindingBlock042
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem relieftagbinding_valid (a : Nat) (h : a<32174) : quickTagTest a=true := by
  by_cases s15750 : a<15750
  ·
    by_cases s7500 : a<7500
    ·
      by_cases s3750 : a<3750
      ·
        by_cases s1500 : a<1500
        ·
          by_cases s750 : a<750
          ·
            exact checkRegionReliefTagBinding0 a (by omega) (by omega)
          ·
            exact checkRegionReliefTagBinding1 a (by omega) (by omega)
        ·
          by_cases s2250 : a<2250
          ·
            exact checkRegionReliefTagBinding2 a (by omega) (by omega)
          ·
            by_cases s3000 : a<3000
            ·
              exact checkRegionReliefTagBinding3 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding4 a (by omega) (by omega)
      ·
        by_cases s5250 : a<5250
        ·
          by_cases s4500 : a<4500
          ·
            exact checkRegionReliefTagBinding5 a (by omega) (by omega)
          ·
            exact checkRegionReliefTagBinding6 a (by omega) (by omega)
        ·
          by_cases s6000 : a<6000
          ·
            exact checkRegionReliefTagBinding7 a (by omega) (by omega)
          ·
            by_cases s6750 : a<6750
            ·
              exact checkRegionReliefTagBinding8 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding9 a (by omega) (by omega)
    ·
      by_cases s11250 : a<11250
      ·
        by_cases s9000 : a<9000
        ·
          by_cases s8250 : a<8250
          ·
            exact checkRegionReliefTagBinding10 a (by omega) (by omega)
          ·
            exact checkRegionReliefTagBinding11 a (by omega) (by omega)
        ·
          by_cases s9750 : a<9750
          ·
            exact checkRegionReliefTagBinding12 a (by omega) (by omega)
          ·
            by_cases s10500 : a<10500
            ·
              exact checkRegionReliefTagBinding13 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding14 a (by omega) (by omega)
      ·
        by_cases s13500 : a<13500
        ·
          by_cases s12000 : a<12000
          ·
            exact checkRegionReliefTagBinding15 a (by omega) (by omega)
          ·
            by_cases s12750 : a<12750
            ·
              exact checkRegionReliefTagBinding16 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding17 a (by omega) (by omega)
        ·
          by_cases s14250 : a<14250
          ·
            exact checkRegionReliefTagBinding18 a (by omega) (by omega)
          ·
            by_cases s15000 : a<15000
            ·
              exact checkRegionReliefTagBinding19 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding20 a (by omega) (by omega)
  ·
    by_cases s24000 : a<24000
    ·
      by_cases s19500 : a<19500
      ·
        by_cases s17250 : a<17250
        ·
          by_cases s16500 : a<16500
          ·
            exact checkRegionReliefTagBinding21 a (by omega) (by omega)
          ·
            exact checkRegionReliefTagBinding22 a (by omega) (by omega)
        ·
          by_cases s18000 : a<18000
          ·
            exact checkRegionReliefTagBinding23 a (by omega) (by omega)
          ·
            by_cases s18750 : a<18750
            ·
              exact checkRegionReliefTagBinding24 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding25 a (by omega) (by omega)
      ·
        by_cases s21750 : a<21750
        ·
          by_cases s20250 : a<20250
          ·
            exact checkRegionReliefTagBinding26 a (by omega) (by omega)
          ·
            by_cases s21000 : a<21000
            ·
              exact checkRegionReliefTagBinding27 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding28 a (by omega) (by omega)
        ·
          by_cases s22500 : a<22500
          ·
            exact checkRegionReliefTagBinding29 a (by omega) (by omega)
          ·
            by_cases s23250 : a<23250
            ·
              exact checkRegionReliefTagBinding30 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding31 a (by omega) (by omega)
    ·
      by_cases s27750 : a<27750
      ·
        by_cases s25500 : a<25500
        ·
          by_cases s24750 : a<24750
          ·
            exact checkRegionReliefTagBinding32 a (by omega) (by omega)
          ·
            exact checkRegionReliefTagBinding33 a (by omega) (by omega)
        ·
          by_cases s26250 : a<26250
          ·
            exact checkRegionReliefTagBinding34 a (by omega) (by omega)
          ·
            by_cases s27000 : a<27000
            ·
              exact checkRegionReliefTagBinding35 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding36 a (by omega) (by omega)
      ·
        by_cases s30000 : a<30000
        ·
          by_cases s28500 : a<28500
          ·
            exact checkRegionReliefTagBinding37 a (by omega) (by omega)
          ·
            by_cases s29250 : a<29250
            ·
              exact checkRegionReliefTagBinding38 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding39 a (by omega) (by omega)
        ·
          by_cases s30750 : a<30750
          ·
            exact checkRegionReliefTagBinding40 a (by omega) (by omega)
          ·
            by_cases s31500 : a<31500
            ·
              exact checkRegionReliefTagBinding41 a (by omega) (by omega)
            ·
              exact checkRegionReliefTagBinding42 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
