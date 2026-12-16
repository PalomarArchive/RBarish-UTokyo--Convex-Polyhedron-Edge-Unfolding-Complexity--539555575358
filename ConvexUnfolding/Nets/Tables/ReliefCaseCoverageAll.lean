module
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock000
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock001
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock002
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock003
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock004
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock005
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock006
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock007
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock008
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock009
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock010
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock011
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock012
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock013
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock014
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock015
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock016
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock017
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock018
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock019
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock020
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock021
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock022
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock023
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock024
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock025
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock026
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock027
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock028
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock029
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock030
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock031
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock032
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock033
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock034
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock035
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock036
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock037
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock038
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock039
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock040
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock041
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock042
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock043
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock044
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock045
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock046
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock047
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock048
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock049
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock050
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock051
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock052
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock053
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock054
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock055
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock056
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock057
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock058
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock059
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock060
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock061
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock062
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock063
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock064
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock065
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock066
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock067
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock068
public import ConvexUnfolding.Nets.Tables.ReliefCaseCoverageBlock069
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefcasecoverage_valid (a : Nat) (h : a<37737) : checkCoverage a=true := by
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
              exact checkRegionReliefCaseCoverage0 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage1 a (by omega) (by omega)
          ·
            by_cases s1620 : a<1620
            ·
              exact checkRegionReliefCaseCoverage2 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage3 a (by omega) (by omega)
        ·
          by_cases s3240 : a<3240
          ·
            by_cases s2700 : a<2700
            ·
              exact checkRegionReliefCaseCoverage4 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage5 a (by omega) (by omega)
          ·
            by_cases s3780 : a<3780
            ·
              exact checkRegionReliefCaseCoverage6 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage7 a (by omega) (by omega)
      ·
        by_cases s6480 : a<6480
        ·
          by_cases s5400 : a<5400
          ·
            by_cases s4860 : a<4860
            ·
              exact checkRegionReliefCaseCoverage8 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage9 a (by omega) (by omega)
          ·
            by_cases s5940 : a<5940
            ·
              exact checkRegionReliefCaseCoverage10 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage11 a (by omega) (by omega)
        ·
          by_cases s7560 : a<7560
          ·
            by_cases s7020 : a<7020
            ·
              exact checkRegionReliefCaseCoverage12 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage13 a (by omega) (by omega)
          ·
            by_cases s8100 : a<8100
            ·
              exact checkRegionReliefCaseCoverage14 a (by omega) (by omega)
            ·
              by_cases s8640 : a<8640
              ·
                exact checkRegionReliefCaseCoverage15 a (by omega) (by omega)
              ·
                exact checkRegionReliefCaseCoverage16 a (by omega) (by omega)
    ·
      by_cases s14040 : a<14040
      ·
        by_cases s11340 : a<11340
        ·
          by_cases s10260 : a<10260
          ·
            by_cases s9720 : a<9720
            ·
              exact checkRegionReliefCaseCoverage17 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage18 a (by omega) (by omega)
          ·
            by_cases s10800 : a<10800
            ·
              exact checkRegionReliefCaseCoverage19 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage20 a (by omega) (by omega)
        ·
          by_cases s12420 : a<12420
          ·
            by_cases s11880 : a<11880
            ·
              exact checkRegionReliefCaseCoverage21 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage22 a (by omega) (by omega)
          ·
            by_cases s12960 : a<12960
            ·
              exact checkRegionReliefCaseCoverage23 a (by omega) (by omega)
            ·
              by_cases s13500 : a<13500
              ·
                exact checkRegionReliefCaseCoverage24 a (by omega) (by omega)
              ·
                exact checkRegionReliefCaseCoverage25 a (by omega) (by omega)
      ·
        by_cases s16200 : a<16200
        ·
          by_cases s15120 : a<15120
          ·
            by_cases s14580 : a<14580
            ·
              exact checkRegionReliefCaseCoverage26 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage27 a (by omega) (by omega)
          ·
            by_cases s15660 : a<15660
            ·
              exact checkRegionReliefCaseCoverage28 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage29 a (by omega) (by omega)
        ·
          by_cases s17280 : a<17280
          ·
            by_cases s16740 : a<16740
            ·
              exact checkRegionReliefCaseCoverage30 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage31 a (by omega) (by omega)
          ·
            by_cases s17820 : a<17820
            ·
              exact checkRegionReliefCaseCoverage32 a (by omega) (by omega)
            ·
              by_cases s18360 : a<18360
              ·
                exact checkRegionReliefCaseCoverage33 a (by omega) (by omega)
              ·
                exact checkRegionReliefCaseCoverage34 a (by omega) (by omega)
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
              exact checkRegionReliefCaseCoverage35 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage36 a (by omega) (by omega)
          ·
            by_cases s20520 : a<20520
            ·
              exact checkRegionReliefCaseCoverage37 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage38 a (by omega) (by omega)
        ·
          by_cases s22140 : a<22140
          ·
            by_cases s21600 : a<21600
            ·
              exact checkRegionReliefCaseCoverage39 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage40 a (by omega) (by omega)
          ·
            by_cases s22680 : a<22680
            ·
              exact checkRegionReliefCaseCoverage41 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage42 a (by omega) (by omega)
      ·
        by_cases s25380 : a<25380
        ·
          by_cases s24300 : a<24300
          ·
            by_cases s23760 : a<23760
            ·
              exact checkRegionReliefCaseCoverage43 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage44 a (by omega) (by omega)
          ·
            by_cases s24840 : a<24840
            ·
              exact checkRegionReliefCaseCoverage45 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage46 a (by omega) (by omega)
        ·
          by_cases s26460 : a<26460
          ·
            by_cases s25920 : a<25920
            ·
              exact checkRegionReliefCaseCoverage47 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage48 a (by omega) (by omega)
          ·
            by_cases s27000 : a<27000
            ·
              exact checkRegionReliefCaseCoverage49 a (by omega) (by omega)
            ·
              by_cases s27540 : a<27540
              ·
                exact checkRegionReliefCaseCoverage50 a (by omega) (by omega)
              ·
                exact checkRegionReliefCaseCoverage51 a (by omega) (by omega)
    ·
      by_cases s32940 : a<32940
      ·
        by_cases s30240 : a<30240
        ·
          by_cases s29160 : a<29160
          ·
            by_cases s28620 : a<28620
            ·
              exact checkRegionReliefCaseCoverage52 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage53 a (by omega) (by omega)
          ·
            by_cases s29700 : a<29700
            ·
              exact checkRegionReliefCaseCoverage54 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage55 a (by omega) (by omega)
        ·
          by_cases s31320 : a<31320
          ·
            by_cases s30780 : a<30780
            ·
              exact checkRegionReliefCaseCoverage56 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage57 a (by omega) (by omega)
          ·
            by_cases s31860 : a<31860
            ·
              exact checkRegionReliefCaseCoverage58 a (by omega) (by omega)
            ·
              by_cases s32400 : a<32400
              ·
                exact checkRegionReliefCaseCoverage59 a (by omega) (by omega)
              ·
                exact checkRegionReliefCaseCoverage60 a (by omega) (by omega)
      ·
        by_cases s35100 : a<35100
        ·
          by_cases s34020 : a<34020
          ·
            by_cases s33480 : a<33480
            ·
              exact checkRegionReliefCaseCoverage61 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage62 a (by omega) (by omega)
          ·
            by_cases s34560 : a<34560
            ·
              exact checkRegionReliefCaseCoverage63 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage64 a (by omega) (by omega)
        ·
          by_cases s36180 : a<36180
          ·
            by_cases s35640 : a<35640
            ·
              exact checkRegionReliefCaseCoverage65 a (by omega) (by omega)
            ·
              exact checkRegionReliefCaseCoverage66 a (by omega) (by omega)
          ·
            by_cases s36720 : a<36720
            ·
              exact checkRegionReliefCaseCoverage67 a (by omega) (by omega)
            ·
              by_cases s37260 : a<37260
              ·
                exact checkRegionReliefCaseCoverage68 a (by omega) (by omega)
              ·
                exact checkRegionReliefCaseCoverage69 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
