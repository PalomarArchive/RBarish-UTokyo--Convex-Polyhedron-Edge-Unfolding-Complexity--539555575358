module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheangle2304 : (List.range' 2304 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2320 : (List.range' 2320 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2336 : (List.range' 2336 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2352 : (List.range' 2352 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2368 : (List.range' 2368 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2384 : (List.range' 2384 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2400 : (List.range' 2400 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2416 : (List.range' 2416 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2432 : (List.range' 2432 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2448 : (List.range' 2448 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2464 : (List.range' 2464 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2480 : (List.range' 2480 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2496 : (List.range' 2496 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2512 : (List.range' 2512 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2528 : (List.range' 2528 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2544 : (List.range' 2544 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
theorem checkRegionReliefCacheAngle9 (a : Nat) (lo : 2304≤a) (hi : a<2560) : RecordCache.checkAngle a=true := by
  by_cases s2432 : a<2432
  ·
    by_cases s2368 : a<2368
    ·
      by_cases s2336 : a<2336
      ·
        by_cases s2320 : a<2320
        ·
          exact List.all_eq_true.mp reliefcacheangle2304 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2352 : a<2352
        ·
          exact List.all_eq_true.mp reliefcacheangle2336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2400 : a<2400
      ·
        by_cases s2384 : a<2384
        ·
          exact List.all_eq_true.mp reliefcacheangle2368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2416 : a<2416
        ·
          exact List.all_eq_true.mp reliefcacheangle2400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2496 : a<2496
    ·
      by_cases s2464 : a<2464
      ·
        by_cases s2448 : a<2448
        ·
          exact List.all_eq_true.mp reliefcacheangle2432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2448 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2480 : a<2480
        ·
          exact List.all_eq_true.mp reliefcacheangle2464 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2528 : a<2528
      ·
        by_cases s2512 : a<2512
        ·
          exact List.all_eq_true.mp reliefcacheangle2496 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2512 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2544 : a<2544
        ·
          exact List.all_eq_true.mp reliefcacheangle2528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2544 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
