module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheangle768 : (List.range' 768 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle784 : (List.range' 784 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle800 : (List.range' 800 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle816 : (List.range' 816 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle832 : (List.range' 832 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle848 : (List.range' 848 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle864 : (List.range' 864 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle880 : (List.range' 880 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle896 : (List.range' 896 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle912 : (List.range' 912 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle928 : (List.range' 928 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle944 : (List.range' 944 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle960 : (List.range' 960 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle976 : (List.range' 976 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle992 : (List.range' 992 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1008 : (List.range' 1008 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
theorem checkRegionReliefCacheAngle3 (a : Nat) (lo : 768≤a) (hi : a<1024) : RecordCache.checkAngle a=true := by
  by_cases s896 : a<896
  ·
    by_cases s832 : a<832
    ·
      by_cases s800 : a<800
      ·
        by_cases s784 : a<784
        ·
          exact List.all_eq_true.mp reliefcacheangle768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle784 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s816 : a<816
        ·
          exact List.all_eq_true.mp reliefcacheangle800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle816 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s864 : a<864
      ·
        by_cases s848 : a<848
        ·
          exact List.all_eq_true.mp reliefcacheangle832 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle848 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s880 : a<880
        ·
          exact List.all_eq_true.mp reliefcacheangle864 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s960 : a<960
    ·
      by_cases s928 : a<928
      ·
        by_cases s912 : a<912
        ·
          exact List.all_eq_true.mp reliefcacheangle896 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle912 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s944 : a<944
        ·
          exact List.all_eq_true.mp reliefcacheangle928 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle944 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s992 : a<992
      ·
        by_cases s976 : a<976
        ·
          exact List.all_eq_true.mp reliefcacheangle960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle976 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1008 : a<1008
        ·
          exact List.all_eq_true.mp reliefcacheangle992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
