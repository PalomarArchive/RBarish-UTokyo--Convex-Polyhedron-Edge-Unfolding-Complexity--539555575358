module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheangle2560 : (List.range' 2560 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2576 : (List.range' 2576 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2592 : (List.range' 2592 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2608 : (List.range' 2608 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2624 : (List.range' 2624 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2640 : (List.range' 2640 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
theorem checkRegionReliefCacheAngle10 (a : Nat) (lo : 2560≤a) (hi : a<2656) : RecordCache.checkAngle a=true := by
  by_cases s2608 : a<2608
  ·
    by_cases s2576 : a<2576
    ·
      exact List.all_eq_true.mp reliefcacheangle2560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2592 : a<2592
      ·
        exact List.all_eq_true.mp reliefcacheangle2576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefcacheangle2592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2624 : a<2624
    ·
      exact List.all_eq_true.mp reliefcacheangle2608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2640 : a<2640
      ·
        exact List.all_eq_true.mp reliefcacheangle2624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefcacheangle2640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
