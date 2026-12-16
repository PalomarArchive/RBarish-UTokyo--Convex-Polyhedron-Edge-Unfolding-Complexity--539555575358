module
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock000
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock001
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock002
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock003
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock004
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock005
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock006
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock007
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock008
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock009
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock010
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock011
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock012
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock013
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock014
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock015
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock016
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock017
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock018
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock019
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock020
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock021
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock022
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock023
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock024
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock025
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock026
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock027
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock028
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock029
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock030
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock031
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock032
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock033
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock034
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock035
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock036
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock037
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock038
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock039
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock040
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock041
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock042
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock043
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock044
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock045
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock046
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock047
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock048
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock049
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock050
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock051
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock052
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock053
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock054
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock055
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock056
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock057
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock058
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock059
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock060
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock061
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock062
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock063
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock064
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock065
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock066
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock067
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock068
public import ConvexUnfolding.Nets.Tables.ReliefAngleEdgeBlock069
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefangleedge_valid (a : Nat) (h : a<37737) : numericAngleCheck a=true := by
  by_cases s18900 : a<18900
  ·
    by_cases s9180 : a<9180
    ·
      by_cases s4320 : a<4320
      ·
        by_cases s2160 : a<2160
        ·
          by_cases s1080 : a<1080
          ·
            by_cases s540 : a<540
            ·
              exact checkRegionReliefAngleEdge0 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge1 a (by omega) (by omega)
          ·
            by_cases s1620 : a<1620
            ·
              exact checkRegionReliefAngleEdge2 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge3 a (by omega) (by omega)
        ·
          by_cases s3240 : a<3240
          ·
            by_cases s2700 : a<2700
            ·
              exact checkRegionReliefAngleEdge4 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge5 a (by omega) (by omega)
          ·
            by_cases s3780 : a<3780
            ·
              exact checkRegionReliefAngleEdge6 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge7 a (by omega) (by omega)
      ·
        by_cases s6480 : a<6480
        ·
          by_cases s5400 : a<5400
          ·
            by_cases s4860 : a<4860
            ·
              exact checkRegionReliefAngleEdge8 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge9 a (by omega) (by omega)
          ·
            by_cases s5940 : a<5940
            ·
              exact checkRegionReliefAngleEdge10 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge11 a (by omega) (by omega)
        ·
          by_cases s7560 : a<7560
          ·
            by_cases s7020 : a<7020
            ·
              exact checkRegionReliefAngleEdge12 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge13 a (by omega) (by omega)
          ·
            by_cases s8100 : a<8100
            ·
              exact checkRegionReliefAngleEdge14 a (by omega) (by omega)
            ·
              by_cases s8640 : a<8640
              ·
                exact checkRegionReliefAngleEdge15 a (by omega) (by omega)
              ·
                exact checkRegionReliefAngleEdge16 a (by omega) (by omega)
    ·
      by_cases s14040 : a<14040
      ·
        by_cases s11340 : a<11340
        ·
          by_cases s10260 : a<10260
          ·
            by_cases s9720 : a<9720
            ·
              exact checkRegionReliefAngleEdge17 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge18 a (by omega) (by omega)
          ·
            by_cases s10800 : a<10800
            ·
              exact checkRegionReliefAngleEdge19 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge20 a (by omega) (by omega)
        ·
          by_cases s12420 : a<12420
          ·
            by_cases s11880 : a<11880
            ·
              exact checkRegionReliefAngleEdge21 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge22 a (by omega) (by omega)
          ·
            by_cases s12960 : a<12960
            ·
              exact checkRegionReliefAngleEdge23 a (by omega) (by omega)
            ·
              by_cases s13500 : a<13500
              ·
                exact checkRegionReliefAngleEdge24 a (by omega) (by omega)
              ·
                exact checkRegionReliefAngleEdge25 a (by omega) (by omega)
      ·
        by_cases s16200 : a<16200
        ·
          by_cases s15120 : a<15120
          ·
            by_cases s14580 : a<14580
            ·
              exact checkRegionReliefAngleEdge26 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge27 a (by omega) (by omega)
          ·
            by_cases s15660 : a<15660
            ·
              exact checkRegionReliefAngleEdge28 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge29 a (by omega) (by omega)
        ·
          by_cases s17280 : a<17280
          ·
            by_cases s16740 : a<16740
            ·
              exact checkRegionReliefAngleEdge30 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge31 a (by omega) (by omega)
          ·
            by_cases s17820 : a<17820
            ·
              exact checkRegionReliefAngleEdge32 a (by omega) (by omega)
            ·
              by_cases s18360 : a<18360
              ·
                exact checkRegionReliefAngleEdge33 a (by omega) (by omega)
              ·
                exact checkRegionReliefAngleEdge34 a (by omega) (by omega)
  ·
    by_cases s28080 : a<28080
    ·
      by_cases s23220 : a<23220
      ·
        by_cases s21060 : a<21060
        ·
          by_cases s19980 : a<19980
          ·
            by_cases s19440 : a<19440
            ·
              exact checkRegionReliefAngleEdge35 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge36 a (by omega) (by omega)
          ·
            by_cases s20520 : a<20520
            ·
              exact checkRegionReliefAngleEdge37 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge38 a (by omega) (by omega)
        ·
          by_cases s22140 : a<22140
          ·
            by_cases s21600 : a<21600
            ·
              exact checkRegionReliefAngleEdge39 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge40 a (by omega) (by omega)
          ·
            by_cases s22680 : a<22680
            ·
              exact checkRegionReliefAngleEdge41 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge42 a (by omega) (by omega)
      ·
        by_cases s25380 : a<25380
        ·
          by_cases s24300 : a<24300
          ·
            by_cases s23760 : a<23760
            ·
              exact checkRegionReliefAngleEdge43 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge44 a (by omega) (by omega)
          ·
            by_cases s24840 : a<24840
            ·
              exact checkRegionReliefAngleEdge45 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge46 a (by omega) (by omega)
        ·
          by_cases s26460 : a<26460
          ·
            by_cases s25920 : a<25920
            ·
              exact checkRegionReliefAngleEdge47 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge48 a (by omega) (by omega)
          ·
            by_cases s27000 : a<27000
            ·
              exact checkRegionReliefAngleEdge49 a (by omega) (by omega)
            ·
              by_cases s27540 : a<27540
              ·
                exact checkRegionReliefAngleEdge50 a (by omega) (by omega)
              ·
                exact checkRegionReliefAngleEdge51 a (by omega) (by omega)
    ·
      by_cases s32940 : a<32940
      ·
        by_cases s30240 : a<30240
        ·
          by_cases s29160 : a<29160
          ·
            by_cases s28620 : a<28620
            ·
              exact checkRegionReliefAngleEdge52 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge53 a (by omega) (by omega)
          ·
            by_cases s29700 : a<29700
            ·
              exact checkRegionReliefAngleEdge54 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge55 a (by omega) (by omega)
        ·
          by_cases s31320 : a<31320
          ·
            by_cases s30780 : a<30780
            ·
              exact checkRegionReliefAngleEdge56 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge57 a (by omega) (by omega)
          ·
            by_cases s31860 : a<31860
            ·
              exact checkRegionReliefAngleEdge58 a (by omega) (by omega)
            ·
              by_cases s32400 : a<32400
              ·
                exact checkRegionReliefAngleEdge59 a (by omega) (by omega)
              ·
                exact checkRegionReliefAngleEdge60 a (by omega) (by omega)
      ·
        by_cases s35100 : a<35100
        ·
          by_cases s34020 : a<34020
          ·
            by_cases s33480 : a<33480
            ·
              exact checkRegionReliefAngleEdge61 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge62 a (by omega) (by omega)
          ·
            by_cases s34560 : a<34560
            ·
              exact checkRegionReliefAngleEdge63 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge64 a (by omega) (by omega)
        ·
          by_cases s36180 : a<36180
          ·
            by_cases s35640 : a<35640
            ·
              exact checkRegionReliefAngleEdge65 a (by omega) (by omega)
            ·
              exact checkRegionReliefAngleEdge66 a (by omega) (by omega)
          ·
            by_cases s36720 : a<36720
            ·
              exact checkRegionReliefAngleEdge67 a (by omega) (by omega)
            ·
              by_cases s37260 : a<37260
              ·
                exact checkRegionReliefAngleEdge68 a (by omega) (by omega)
              ·
                exact checkRegionReliefAngleEdge69 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
