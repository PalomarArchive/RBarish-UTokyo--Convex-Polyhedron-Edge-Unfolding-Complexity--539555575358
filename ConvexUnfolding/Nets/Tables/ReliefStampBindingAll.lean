module
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock000
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock001
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock002
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock003
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock004
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock005
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock006
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock007
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock008
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock009
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock010
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock011
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock012
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock013
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock014
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock015
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock016
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock017
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock018
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock019
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock020
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock021
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock022
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock023
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock024
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock025
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock026
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock027
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock028
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock029
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock030
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock031
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock032
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock033
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock034
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock035
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock036
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock037
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock038
public import ConvexUnfolding.Nets.Tables.ReliefStampBindingBlock039
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefstampbinding_valid (a : Nat) (h : a<37737) : stampTest a=true := by
  by_cases s19200 : a<19200
  ·
    by_cases s9600 : a<9600
    ·
      by_cases s4800 : a<4800
      ·
        by_cases s1920 : a<1920
        ·
          by_cases s960 : a<960
          ·
            exact checkRegionReliefStampBinding0 a (by omega) (by omega)
          ·
            exact checkRegionReliefStampBinding1 a (by omega) (by omega)
        ·
          by_cases s2880 : a<2880
          ·
            exact checkRegionReliefStampBinding2 a (by omega) (by omega)
          ·
            by_cases s3840 : a<3840
            ·
              exact checkRegionReliefStampBinding3 a (by omega) (by omega)
            ·
              exact checkRegionReliefStampBinding4 a (by omega) (by omega)
      ·
        by_cases s6720 : a<6720
        ·
          by_cases s5760 : a<5760
          ·
            exact checkRegionReliefStampBinding5 a (by omega) (by omega)
          ·
            exact checkRegionReliefStampBinding6 a (by omega) (by omega)
        ·
          by_cases s7680 : a<7680
          ·
            exact checkRegionReliefStampBinding7 a (by omega) (by omega)
          ·
            by_cases s8640 : a<8640
            ·
              exact checkRegionReliefStampBinding8 a (by omega) (by omega)
            ·
              exact checkRegionReliefStampBinding9 a (by omega) (by omega)
    ·
      by_cases s14400 : a<14400
      ·
        by_cases s11520 : a<11520
        ·
          by_cases s10560 : a<10560
          ·
            exact checkRegionReliefStampBinding10 a (by omega) (by omega)
          ·
            exact checkRegionReliefStampBinding11 a (by omega) (by omega)
        ·
          by_cases s12480 : a<12480
          ·
            exact checkRegionReliefStampBinding12 a (by omega) (by omega)
          ·
            by_cases s13440 : a<13440
            ·
              exact checkRegionReliefStampBinding13 a (by omega) (by omega)
            ·
              exact checkRegionReliefStampBinding14 a (by omega) (by omega)
      ·
        by_cases s16320 : a<16320
        ·
          by_cases s15360 : a<15360
          ·
            exact checkRegionReliefStampBinding15 a (by omega) (by omega)
          ·
            exact checkRegionReliefStampBinding16 a (by omega) (by omega)
        ·
          by_cases s17280 : a<17280
          ·
            exact checkRegionReliefStampBinding17 a (by omega) (by omega)
          ·
            by_cases s18240 : a<18240
            ·
              exact checkRegionReliefStampBinding18 a (by omega) (by omega)
            ·
              exact checkRegionReliefStampBinding19 a (by omega) (by omega)
  ·
    by_cases s28800 : a<28800
    ·
      by_cases s24000 : a<24000
      ·
        by_cases s21120 : a<21120
        ·
          by_cases s20160 : a<20160
          ·
            exact checkRegionReliefStampBinding20 a (by omega) (by omega)
          ·
            exact checkRegionReliefStampBinding21 a (by omega) (by omega)
        ·
          by_cases s22080 : a<22080
          ·
            exact checkRegionReliefStampBinding22 a (by omega) (by omega)
          ·
            by_cases s23040 : a<23040
            ·
              exact checkRegionReliefStampBinding23 a (by omega) (by omega)
            ·
              exact checkRegionReliefStampBinding24 a (by omega) (by omega)
      ·
        by_cases s25920 : a<25920
        ·
          by_cases s24960 : a<24960
          ·
            exact checkRegionReliefStampBinding25 a (by omega) (by omega)
          ·
            exact checkRegionReliefStampBinding26 a (by omega) (by omega)
        ·
          by_cases s26880 : a<26880
          ·
            exact checkRegionReliefStampBinding27 a (by omega) (by omega)
          ·
            by_cases s27840 : a<27840
            ·
              exact checkRegionReliefStampBinding28 a (by omega) (by omega)
            ·
              exact checkRegionReliefStampBinding29 a (by omega) (by omega)
    ·
      by_cases s33600 : a<33600
      ·
        by_cases s30720 : a<30720
        ·
          by_cases s29760 : a<29760
          ·
            exact checkRegionReliefStampBinding30 a (by omega) (by omega)
          ·
            exact checkRegionReliefStampBinding31 a (by omega) (by omega)
        ·
          by_cases s31680 : a<31680
          ·
            exact checkRegionReliefStampBinding32 a (by omega) (by omega)
          ·
            by_cases s32640 : a<32640
            ·
              exact checkRegionReliefStampBinding33 a (by omega) (by omega)
            ·
              exact checkRegionReliefStampBinding34 a (by omega) (by omega)
      ·
        by_cases s35520 : a<35520
        ·
          by_cases s34560 : a<34560
          ·
            exact checkRegionReliefStampBinding35 a (by omega) (by omega)
          ·
            exact checkRegionReliefStampBinding36 a (by omega) (by omega)
        ·
          by_cases s36480 : a<36480
          ·
            exact checkRegionReliefStampBinding37 a (by omega) (by omega)
          ·
            by_cases s37440 : a<37440
            ·
              exact checkRegionReliefStampBinding38 a (by omega) (by omega)
            ·
              exact checkRegionReliefStampBinding39 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
