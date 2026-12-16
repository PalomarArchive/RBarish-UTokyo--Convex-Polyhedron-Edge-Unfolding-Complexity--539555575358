module
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock000
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock001
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock002
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock003
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock004
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock005
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock006
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock007
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock008
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock009
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleBlock010
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
theorem reliefcacheangle_valid (a : Nat) (h : a<2656) : RecordCache.checkAngle a=true := by
  by_cases s1280 : a<1280
  ·
    by_cases s512 : a<512
    ·
      by_cases s256 : a<256
      ·
        exact checkRegionReliefCacheAngle0 a (by omega) (by omega)
      ·
        exact checkRegionReliefCacheAngle1 a (by omega) (by omega)
    ·
      by_cases s768 : a<768
      ·
        exact checkRegionReliefCacheAngle2 a (by omega) (by omega)
      ·
        by_cases s1024 : a<1024
        ·
          exact checkRegionReliefCacheAngle3 a (by omega) (by omega)
        ·
          exact checkRegionReliefCacheAngle4 a (by omega) (by omega)
  ·
    by_cases s2048 : a<2048
    ·
      by_cases s1536 : a<1536
      ·
        exact checkRegionReliefCacheAngle5 a (by omega) (by omega)
      ·
        by_cases s1792 : a<1792
        ·
          exact checkRegionReliefCacheAngle6 a (by omega) (by omega)
        ·
          exact checkRegionReliefCacheAngle7 a (by omega) (by omega)
    ·
      by_cases s2304 : a<2304
      ·
        exact checkRegionReliefCacheAngle8 a (by omega) (by omega)
      ·
        by_cases s2560 : a<2560
        ·
          exact checkRegionReliefCacheAngle9 a (by omega) (by omega)
        ·
          exact checkRegionReliefCacheAngle10 a (by omega) (by omega)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
