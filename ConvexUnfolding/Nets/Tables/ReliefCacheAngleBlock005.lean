module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheangle1280 : (List.range' 1280 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1296 : (List.range' 1296 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1312 : (List.range' 1312 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1328 : (List.range' 1328 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1344 : (List.range' 1344 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1360 : (List.range' 1360 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1376 : (List.range' 1376 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1392 : (List.range' 1392 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1408 : (List.range' 1408 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1424 : (List.range' 1424 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1440 : (List.range' 1440 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1456 : (List.range' 1456 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1472 : (List.range' 1472 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1488 : (List.range' 1488 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1504 : (List.range' 1504 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1520 : (List.range' 1520 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
theorem checkRegionReliefCacheAngle5 (a : Nat) (lo : 1280≤a) (hi : a<1536) : RecordCache.checkAngle a=true := by
  by_cases s1408 : a<1408
  ·
    by_cases s1344 : a<1344
    ·
      by_cases s1312 : a<1312
      ·
        by_cases s1296 : a<1296
        ·
          exact List.all_eq_true.mp reliefcacheangle1280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1296 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1328 : a<1328
        ·
          exact List.all_eq_true.mp reliefcacheangle1312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1328 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1376 : a<1376
      ·
        by_cases s1360 : a<1360
        ·
          exact List.all_eq_true.mp reliefcacheangle1344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1392 : a<1392
        ·
          exact List.all_eq_true.mp reliefcacheangle1376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1472 : a<1472
    ·
      by_cases s1440 : a<1440
      ·
        by_cases s1424 : a<1424
        ·
          exact List.all_eq_true.mp reliefcacheangle1408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1424 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1456 : a<1456
        ·
          exact List.all_eq_true.mp reliefcacheangle1440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1504 : a<1504
      ·
        by_cases s1488 : a<1488
        ·
          exact List.all_eq_true.mp reliefcacheangle1472 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1488 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1520 : a<1520
        ·
          exact List.all_eq_true.mp reliefcacheangle1504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
