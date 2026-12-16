module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheangle1024 : (List.range' 1024 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1040 : (List.range' 1040 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1056 : (List.range' 1056 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1072 : (List.range' 1072 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1088 : (List.range' 1088 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1104 : (List.range' 1104 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1120 : (List.range' 1120 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1136 : (List.range' 1136 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1152 : (List.range' 1152 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1168 : (List.range' 1168 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1184 : (List.range' 1184 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1200 : (List.range' 1200 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1216 : (List.range' 1216 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1232 : (List.range' 1232 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1248 : (List.range' 1248 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1264 : (List.range' 1264 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
theorem checkRegionReliefCacheAngle4 (a : Nat) (lo : 1024≤a) (hi : a<1280) : RecordCache.checkAngle a=true := by
  by_cases s1152 : a<1152
  ·
    by_cases s1088 : a<1088
    ·
      by_cases s1056 : a<1056
      ·
        by_cases s1040 : a<1040
        ·
          exact List.all_eq_true.mp reliefcacheangle1024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1072 : a<1072
        ·
          exact List.all_eq_true.mp reliefcacheangle1056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1120 : a<1120
      ·
        by_cases s1104 : a<1104
        ·
          exact List.all_eq_true.mp reliefcacheangle1088 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1136 : a<1136
        ·
          exact List.all_eq_true.mp reliefcacheangle1120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1136 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1216 : a<1216
    ·
      by_cases s1184 : a<1184
      ·
        by_cases s1168 : a<1168
        ·
          exact List.all_eq_true.mp reliefcacheangle1152 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1200 : a<1200
        ·
          exact List.all_eq_true.mp reliefcacheangle1184 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1248 : a<1248
      ·
        by_cases s1232 : a<1232
        ·
          exact List.all_eq_true.mp reliefcacheangle1216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1232 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1264 : a<1264
        ·
          exact List.all_eq_true.mp reliefcacheangle1248 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
