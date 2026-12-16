module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheangle512 : (List.range' 512 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle528 : (List.range' 528 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle544 : (List.range' 544 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle560 : (List.range' 560 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle576 : (List.range' 576 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle592 : (List.range' 592 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle608 : (List.range' 608 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle624 : (List.range' 624 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle640 : (List.range' 640 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle656 : (List.range' 656 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle672 : (List.range' 672 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle688 : (List.range' 688 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle704 : (List.range' 704 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle720 : (List.range' 720 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle736 : (List.range' 736 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle752 : (List.range' 752 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
theorem checkRegionReliefCacheAngle2 (a : Nat) (lo : 512≤a) (hi : a<768) : RecordCache.checkAngle a=true := by
  by_cases s640 : a<640
  ·
    by_cases s576 : a<576
    ·
      by_cases s544 : a<544
      ·
        by_cases s528 : a<528
        ·
          exact List.all_eq_true.mp reliefcacheangle512 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s560 : a<560
        ·
          exact List.all_eq_true.mp reliefcacheangle544 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s608 : a<608
      ·
        by_cases s592 : a<592
        ·
          exact List.all_eq_true.mp reliefcacheangle576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s624 : a<624
        ·
          exact List.all_eq_true.mp reliefcacheangle608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s704 : a<704
    ·
      by_cases s672 : a<672
      ·
        by_cases s656 : a<656
        ·
          exact List.all_eq_true.mp reliefcacheangle640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle656 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s688 : a<688
        ·
          exact List.all_eq_true.mp reliefcacheangle672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle688 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s736 : a<736
      ·
        by_cases s720 : a<720
        ·
          exact List.all_eq_true.mp reliefcacheangle704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s752 : a<752
        ·
          exact List.all_eq_true.mp reliefcacheangle736 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle752 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
