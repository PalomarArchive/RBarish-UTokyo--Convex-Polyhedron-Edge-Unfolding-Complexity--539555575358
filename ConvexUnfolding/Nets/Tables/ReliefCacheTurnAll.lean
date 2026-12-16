module
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock000
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock001
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock002
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock003
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock004
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock005
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock006
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock007
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock008
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock009
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock010
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnBlock011
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefcacheturn_valid (a : Nat) (h : a<1486) : RecordCache.checkTurn a=true := by
  by_cases s768 : a<768
  ·
    by_cases s384 : a<384
    ·
      by_cases s128 : a<128
      ·
        exact checkRegionReliefCacheTurn0 a (by omega) (by omega)
      ·
        by_cases s256 : a<256
        ·
          exact checkRegionReliefCacheTurn1 a (by omega) (by omega)
        ·
          exact checkRegionReliefCacheTurn2 a (by omega) (by omega)
    ·
      by_cases s512 : a<512
      ·
        exact checkRegionReliefCacheTurn3 a (by omega) (by omega)
      ·
        by_cases s640 : a<640
        ·
          exact checkRegionReliefCacheTurn4 a (by omega) (by omega)
        ·
          exact checkRegionReliefCacheTurn5 a (by omega) (by omega)
  ·
    by_cases s1152 : a<1152
    ·
      by_cases s896 : a<896
      ·
        exact checkRegionReliefCacheTurn6 a (by omega) (by omega)
      ·
        by_cases s1024 : a<1024
        ·
          exact checkRegionReliefCacheTurn7 a (by omega) (by omega)
        ·
          exact checkRegionReliefCacheTurn8 a (by omega) (by omega)
    ·
      by_cases s1280 : a<1280
      ·
        exact checkRegionReliefCacheTurn9 a (by omega) (by omega)
      ·
        by_cases s1408 : a<1408
        ·
          exact checkRegionReliefCacheTurn10 a (by omega) (by omega)
        ·
          exact checkRegionReliefCacheTurn11 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
