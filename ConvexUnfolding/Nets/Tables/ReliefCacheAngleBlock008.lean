module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheangle2048 : (List.range' 2048 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2064 : (List.range' 2064 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2080 : (List.range' 2080 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2096 : (List.range' 2096 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2112 : (List.range' 2112 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2128 : (List.range' 2128 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2144 : (List.range' 2144 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2160 : (List.range' 2160 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2176 : (List.range' 2176 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2192 : (List.range' 2192 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2208 : (List.range' 2208 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2224 : (List.range' 2224 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2240 : (List.range' 2240 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2256 : (List.range' 2256 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2272 : (List.range' 2272 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2288 : (List.range' 2288 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
theorem checkRegionReliefCacheAngle8 (a : Nat) (lo : 2048≤a) (hi : a<2304) : RecordCache.checkAngle a=true := by
  by_cases s2176 : a<2176
  ·
    by_cases s2112 : a<2112
    ·
      by_cases s2080 : a<2080
      ·
        by_cases s2064 : a<2064
        ·
          exact List.all_eq_true.mp reliefcacheangle2048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2064 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2096 : a<2096
        ·
          exact List.all_eq_true.mp reliefcacheangle2080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2144 : a<2144
      ·
        by_cases s2128 : a<2128
        ·
          exact List.all_eq_true.mp reliefcacheangle2112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2160 : a<2160
        ·
          exact List.all_eq_true.mp reliefcacheangle2144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2240 : a<2240
    ·
      by_cases s2208 : a<2208
      ·
        by_cases s2192 : a<2192
        ·
          exact List.all_eq_true.mp reliefcacheangle2176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2224 : a<2224
        ·
          exact List.all_eq_true.mp reliefcacheangle2208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2272 : a<2272
      ·
        by_cases s2256 : a<2256
        ·
          exact List.all_eq_true.mp reliefcacheangle2240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2288 : a<2288
        ·
          exact List.all_eq_true.mp reliefcacheangle2272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
