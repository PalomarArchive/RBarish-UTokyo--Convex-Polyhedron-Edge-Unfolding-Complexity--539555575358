module
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock000
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock001
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock002
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock003
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock004
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock005
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock006
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock007
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock008
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock009
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock010
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock011
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock012
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock013
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock014
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock015
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock016
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock017
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock018
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock019
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock020
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock021
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock022
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock023
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock024
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock025
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock026
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock027
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock028
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock029
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock030
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock031
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock032
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock033
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock034
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock035
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock036
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock037
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock038
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock039
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock040
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock041
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock042
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock043
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock044
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock045
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock046
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock047
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock048
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock049
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock050
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock051
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock052
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock053
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock054
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock055
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock056
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock057
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock058
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock059
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock060
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock061
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsBlock062
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefcacheslots_valid (a : Nat) (h : a<32174) : RecordCache.checkSlots a=true := by
  by_cases s15872 : a<15872
  ·
    by_cases s7680 : a<7680
    ·
      by_cases s3584 : a<3584
      ·
        by_cases s1536 : a<1536
        ·
          by_cases s512 : a<512
          ·
            exact checkRegionReliefCacheSlots0 a (by omega) (by omega)
          ·
            by_cases s1024 : a<1024
            ·
              exact checkRegionReliefCacheSlots1 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots2 a (by omega) (by omega)
        ·
          by_cases s2560 : a<2560
          ·
            by_cases s2048 : a<2048
            ·
              exact checkRegionReliefCacheSlots3 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots4 a (by omega) (by omega)
          ·
            by_cases s3072 : a<3072
            ·
              exact checkRegionReliefCacheSlots5 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots6 a (by omega) (by omega)
      ·
        by_cases s5632 : a<5632
        ·
          by_cases s4608 : a<4608
          ·
            by_cases s4096 : a<4096
            ·
              exact checkRegionReliefCacheSlots7 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots8 a (by omega) (by omega)
          ·
            by_cases s5120 : a<5120
            ·
              exact checkRegionReliefCacheSlots9 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots10 a (by omega) (by omega)
        ·
          by_cases s6656 : a<6656
          ·
            by_cases s6144 : a<6144
            ·
              exact checkRegionReliefCacheSlots11 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots12 a (by omega) (by omega)
          ·
            by_cases s7168 : a<7168
            ·
              exact checkRegionReliefCacheSlots13 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots14 a (by omega) (by omega)
    ·
      by_cases s11776 : a<11776
      ·
        by_cases s9728 : a<9728
        ·
          by_cases s8704 : a<8704
          ·
            by_cases s8192 : a<8192
            ·
              exact checkRegionReliefCacheSlots15 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots16 a (by omega) (by omega)
          ·
            by_cases s9216 : a<9216
            ·
              exact checkRegionReliefCacheSlots17 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots18 a (by omega) (by omega)
        ·
          by_cases s10752 : a<10752
          ·
            by_cases s10240 : a<10240
            ·
              exact checkRegionReliefCacheSlots19 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots20 a (by omega) (by omega)
          ·
            by_cases s11264 : a<11264
            ·
              exact checkRegionReliefCacheSlots21 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots22 a (by omega) (by omega)
      ·
        by_cases s13824 : a<13824
        ·
          by_cases s12800 : a<12800
          ·
            by_cases s12288 : a<12288
            ·
              exact checkRegionReliefCacheSlots23 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots24 a (by omega) (by omega)
          ·
            by_cases s13312 : a<13312
            ·
              exact checkRegionReliefCacheSlots25 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots26 a (by omega) (by omega)
        ·
          by_cases s14848 : a<14848
          ·
            by_cases s14336 : a<14336
            ·
              exact checkRegionReliefCacheSlots27 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots28 a (by omega) (by omega)
          ·
            by_cases s15360 : a<15360
            ·
              exact checkRegionReliefCacheSlots29 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots30 a (by omega) (by omega)
  ·
    by_cases s24064 : a<24064
    ·
      by_cases s19968 : a<19968
      ·
        by_cases s17920 : a<17920
        ·
          by_cases s16896 : a<16896
          ·
            by_cases s16384 : a<16384
            ·
              exact checkRegionReliefCacheSlots31 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots32 a (by omega) (by omega)
          ·
            by_cases s17408 : a<17408
            ·
              exact checkRegionReliefCacheSlots33 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots34 a (by omega) (by omega)
        ·
          by_cases s18944 : a<18944
          ·
            by_cases s18432 : a<18432
            ·
              exact checkRegionReliefCacheSlots35 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots36 a (by omega) (by omega)
          ·
            by_cases s19456 : a<19456
            ·
              exact checkRegionReliefCacheSlots37 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots38 a (by omega) (by omega)
      ·
        by_cases s22016 : a<22016
        ·
          by_cases s20992 : a<20992
          ·
            by_cases s20480 : a<20480
            ·
              exact checkRegionReliefCacheSlots39 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots40 a (by omega) (by omega)
          ·
            by_cases s21504 : a<21504
            ·
              exact checkRegionReliefCacheSlots41 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots42 a (by omega) (by omega)
        ·
          by_cases s23040 : a<23040
          ·
            by_cases s22528 : a<22528
            ·
              exact checkRegionReliefCacheSlots43 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots44 a (by omega) (by omega)
          ·
            by_cases s23552 : a<23552
            ·
              exact checkRegionReliefCacheSlots45 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots46 a (by omega) (by omega)
    ·
      by_cases s28160 : a<28160
      ·
        by_cases s26112 : a<26112
        ·
          by_cases s25088 : a<25088
          ·
            by_cases s24576 : a<24576
            ·
              exact checkRegionReliefCacheSlots47 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots48 a (by omega) (by omega)
          ·
            by_cases s25600 : a<25600
            ·
              exact checkRegionReliefCacheSlots49 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots50 a (by omega) (by omega)
        ·
          by_cases s27136 : a<27136
          ·
            by_cases s26624 : a<26624
            ·
              exact checkRegionReliefCacheSlots51 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots52 a (by omega) (by omega)
          ·
            by_cases s27648 : a<27648
            ·
              exact checkRegionReliefCacheSlots53 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots54 a (by omega) (by omega)
      ·
        by_cases s30208 : a<30208
        ·
          by_cases s29184 : a<29184
          ·
            by_cases s28672 : a<28672
            ·
              exact checkRegionReliefCacheSlots55 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots56 a (by omega) (by omega)
          ·
            by_cases s29696 : a<29696
            ·
              exact checkRegionReliefCacheSlots57 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots58 a (by omega) (by omega)
        ·
          by_cases s31232 : a<31232
          ·
            by_cases s30720 : a<30720
            ·
              exact checkRegionReliefCacheSlots59 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots60 a (by omega) (by omega)
          ·
            by_cases s31744 : a<31744
            ·
              exact checkRegionReliefCacheSlots61 a (by omega) (by omega)
            ·
              exact checkRegionReliefCacheSlots62 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
