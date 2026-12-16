module
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock000
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock001
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock002
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock003
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock004
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock005
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock006
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock007
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock008
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock009
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock010
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock011
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock012
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock013
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock014
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock015
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock016
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock017
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock018
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock019
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock020
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock021
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock022
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock023
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock024
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock025
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock026
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock027
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock028
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock029
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock030
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock031
public import ConvexUnfolding.Nets.Tables.ReliefGroupChecksBlock032
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefgroupchecks_valid (a : Nat) (h : a<8306) : groupCheck a=true := by
  by_cases s4096 : a<4096
  ·
    by_cases s2048 : a<2048
    ·
      by_cases s1024 : a<1024
      ·
        by_cases s512 : a<512
        ·
          by_cases s256 : a<256
          ·
            exact checkRegionReliefGroupChecks0 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks1 a (by omega) (by omega)
        ·
          by_cases s768 : a<768
          ·
            exact checkRegionReliefGroupChecks2 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks3 a (by omega) (by omega)
      ·
        by_cases s1536 : a<1536
        ·
          by_cases s1280 : a<1280
          ·
            exact checkRegionReliefGroupChecks4 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks5 a (by omega) (by omega)
        ·
          by_cases s1792 : a<1792
          ·
            exact checkRegionReliefGroupChecks6 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks7 a (by omega) (by omega)
    ·
      by_cases s3072 : a<3072
      ·
        by_cases s2560 : a<2560
        ·
          by_cases s2304 : a<2304
          ·
            exact checkRegionReliefGroupChecks8 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks9 a (by omega) (by omega)
        ·
          by_cases s2816 : a<2816
          ·
            exact checkRegionReliefGroupChecks10 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks11 a (by omega) (by omega)
      ·
        by_cases s3584 : a<3584
        ·
          by_cases s3328 : a<3328
          ·
            exact checkRegionReliefGroupChecks12 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks13 a (by omega) (by omega)
        ·
          by_cases s3840 : a<3840
          ·
            exact checkRegionReliefGroupChecks14 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks15 a (by omega) (by omega)
  ·
    by_cases s6144 : a<6144
    ·
      by_cases s5120 : a<5120
      ·
        by_cases s4608 : a<4608
        ·
          by_cases s4352 : a<4352
          ·
            exact checkRegionReliefGroupChecks16 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks17 a (by omega) (by omega)
        ·
          by_cases s4864 : a<4864
          ·
            exact checkRegionReliefGroupChecks18 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks19 a (by omega) (by omega)
      ·
        by_cases s5632 : a<5632
        ·
          by_cases s5376 : a<5376
          ·
            exact checkRegionReliefGroupChecks20 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks21 a (by omega) (by omega)
        ·
          by_cases s5888 : a<5888
          ·
            exact checkRegionReliefGroupChecks22 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks23 a (by omega) (by omega)
    ·
      by_cases s7168 : a<7168
      ·
        by_cases s6656 : a<6656
        ·
          by_cases s6400 : a<6400
          ·
            exact checkRegionReliefGroupChecks24 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks25 a (by omega) (by omega)
        ·
          by_cases s6912 : a<6912
          ·
            exact checkRegionReliefGroupChecks26 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks27 a (by omega) (by omega)
      ·
        by_cases s7680 : a<7680
        ·
          by_cases s7424 : a<7424
          ·
            exact checkRegionReliefGroupChecks28 a (by omega) (by omega)
          ·
            exact checkRegionReliefGroupChecks29 a (by omega) (by omega)
        ·
          by_cases s7936 : a<7936
          ·
            exact checkRegionReliefGroupChecks30 a (by omega) (by omega)
          ·
            by_cases s8192 : a<8192
            ·
              exact checkRegionReliefGroupChecks31 a (by omega) (by omega)
            ·
              exact checkRegionReliefGroupChecks32 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
