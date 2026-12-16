module
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock000
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock001
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock002
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock003
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock004
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock005
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock006
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock007
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock008
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock009
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock010
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock011
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock012
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock013
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock014
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock015
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock016
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock017
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock018
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock019
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock020
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock021
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock022
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock023
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock024
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock025
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock026
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock027
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock028
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock029
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock030
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock031
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock032
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock033
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock034
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock035
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock036
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock037
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock038
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock039
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock040
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock041
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock042
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock043
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock044
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock045
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock046
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock047
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock048
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock049
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock050
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock051
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock052
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock053
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock054
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock055
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock056
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock057
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock058
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock059
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock060
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock061
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock062
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock063
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock064
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock065
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock066
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock067
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock068
public import ConvexUnfolding.Nets.Tables.ReliefVertexIndexBlock069
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefvertexindex_valid (a : Nat) (h : a<37737) : quickIndex a=true := by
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
              exact checkRegionReliefVertexIndex0 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex1 a (by omega) (by omega)
          ·
            by_cases s1620 : a<1620
            ·
              exact checkRegionReliefVertexIndex2 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex3 a (by omega) (by omega)
        ·
          by_cases s3240 : a<3240
          ·
            by_cases s2700 : a<2700
            ·
              exact checkRegionReliefVertexIndex4 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex5 a (by omega) (by omega)
          ·
            by_cases s3780 : a<3780
            ·
              exact checkRegionReliefVertexIndex6 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex7 a (by omega) (by omega)
      ·
        by_cases s6480 : a<6480
        ·
          by_cases s5400 : a<5400
          ·
            by_cases s4860 : a<4860
            ·
              exact checkRegionReliefVertexIndex8 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex9 a (by omega) (by omega)
          ·
            by_cases s5940 : a<5940
            ·
              exact checkRegionReliefVertexIndex10 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex11 a (by omega) (by omega)
        ·
          by_cases s7560 : a<7560
          ·
            by_cases s7020 : a<7020
            ·
              exact checkRegionReliefVertexIndex12 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex13 a (by omega) (by omega)
          ·
            by_cases s8100 : a<8100
            ·
              exact checkRegionReliefVertexIndex14 a (by omega) (by omega)
            ·
              by_cases s8640 : a<8640
              ·
                exact checkRegionReliefVertexIndex15 a (by omega) (by omega)
              ·
                exact checkRegionReliefVertexIndex16 a (by omega) (by omega)
    ·
      by_cases s14040 : a<14040
      ·
        by_cases s11340 : a<11340
        ·
          by_cases s10260 : a<10260
          ·
            by_cases s9720 : a<9720
            ·
              exact checkRegionReliefVertexIndex17 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex18 a (by omega) (by omega)
          ·
            by_cases s10800 : a<10800
            ·
              exact checkRegionReliefVertexIndex19 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex20 a (by omega) (by omega)
        ·
          by_cases s12420 : a<12420
          ·
            by_cases s11880 : a<11880
            ·
              exact checkRegionReliefVertexIndex21 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex22 a (by omega) (by omega)
          ·
            by_cases s12960 : a<12960
            ·
              exact checkRegionReliefVertexIndex23 a (by omega) (by omega)
            ·
              by_cases s13500 : a<13500
              ·
                exact checkRegionReliefVertexIndex24 a (by omega) (by omega)
              ·
                exact checkRegionReliefVertexIndex25 a (by omega) (by omega)
      ·
        by_cases s16200 : a<16200
        ·
          by_cases s15120 : a<15120
          ·
            by_cases s14580 : a<14580
            ·
              exact checkRegionReliefVertexIndex26 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex27 a (by omega) (by omega)
          ·
            by_cases s15660 : a<15660
            ·
              exact checkRegionReliefVertexIndex28 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex29 a (by omega) (by omega)
        ·
          by_cases s17280 : a<17280
          ·
            by_cases s16740 : a<16740
            ·
              exact checkRegionReliefVertexIndex30 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex31 a (by omega) (by omega)
          ·
            by_cases s17820 : a<17820
            ·
              exact checkRegionReliefVertexIndex32 a (by omega) (by omega)
            ·
              by_cases s18360 : a<18360
              ·
                exact checkRegionReliefVertexIndex33 a (by omega) (by omega)
              ·
                exact checkRegionReliefVertexIndex34 a (by omega) (by omega)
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
              exact checkRegionReliefVertexIndex35 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex36 a (by omega) (by omega)
          ·
            by_cases s20520 : a<20520
            ·
              exact checkRegionReliefVertexIndex37 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex38 a (by omega) (by omega)
        ·
          by_cases s22140 : a<22140
          ·
            by_cases s21600 : a<21600
            ·
              exact checkRegionReliefVertexIndex39 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex40 a (by omega) (by omega)
          ·
            by_cases s22680 : a<22680
            ·
              exact checkRegionReliefVertexIndex41 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex42 a (by omega) (by omega)
      ·
        by_cases s25380 : a<25380
        ·
          by_cases s24300 : a<24300
          ·
            by_cases s23760 : a<23760
            ·
              exact checkRegionReliefVertexIndex43 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex44 a (by omega) (by omega)
          ·
            by_cases s24840 : a<24840
            ·
              exact checkRegionReliefVertexIndex45 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex46 a (by omega) (by omega)
        ·
          by_cases s26460 : a<26460
          ·
            by_cases s25920 : a<25920
            ·
              exact checkRegionReliefVertexIndex47 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex48 a (by omega) (by omega)
          ·
            by_cases s27000 : a<27000
            ·
              exact checkRegionReliefVertexIndex49 a (by omega) (by omega)
            ·
              by_cases s27540 : a<27540
              ·
                exact checkRegionReliefVertexIndex50 a (by omega) (by omega)
              ·
                exact checkRegionReliefVertexIndex51 a (by omega) (by omega)
    ·
      by_cases s32940 : a<32940
      ·
        by_cases s30240 : a<30240
        ·
          by_cases s29160 : a<29160
          ·
            by_cases s28620 : a<28620
            ·
              exact checkRegionReliefVertexIndex52 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex53 a (by omega) (by omega)
          ·
            by_cases s29700 : a<29700
            ·
              exact checkRegionReliefVertexIndex54 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex55 a (by omega) (by omega)
        ·
          by_cases s31320 : a<31320
          ·
            by_cases s30780 : a<30780
            ·
              exact checkRegionReliefVertexIndex56 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex57 a (by omega) (by omega)
          ·
            by_cases s31860 : a<31860
            ·
              exact checkRegionReliefVertexIndex58 a (by omega) (by omega)
            ·
              by_cases s32400 : a<32400
              ·
                exact checkRegionReliefVertexIndex59 a (by omega) (by omega)
              ·
                exact checkRegionReliefVertexIndex60 a (by omega) (by omega)
      ·
        by_cases s35100 : a<35100
        ·
          by_cases s34020 : a<34020
          ·
            by_cases s33480 : a<33480
            ·
              exact checkRegionReliefVertexIndex61 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex62 a (by omega) (by omega)
          ·
            by_cases s34560 : a<34560
            ·
              exact checkRegionReliefVertexIndex63 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex64 a (by omega) (by omega)
        ·
          by_cases s36180 : a<36180
          ·
            by_cases s35640 : a<35640
            ·
              exact checkRegionReliefVertexIndex65 a (by omega) (by omega)
            ·
              exact checkRegionReliefVertexIndex66 a (by omega) (by omega)
          ·
            by_cases s36720 : a<36720
            ·
              exact checkRegionReliefVertexIndex67 a (by omega) (by omega)
            ·
              by_cases s37260 : a<37260
              ·
                exact checkRegionReliefVertexIndex68 a (by omega) (by omega)
              ·
                exact checkRegionReliefVertexIndex69 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
