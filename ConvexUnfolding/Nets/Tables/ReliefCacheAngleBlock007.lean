module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheangle1792 : (List.range' 1792 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1808 : (List.range' 1808 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1824 : (List.range' 1824 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1840 : (List.range' 1840 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1856 : (List.range' 1856 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1872 : (List.range' 1872 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1888 : (List.range' 1888 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1904 : (List.range' 1904 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1920 : (List.range' 1920 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1936 : (List.range' 1936 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1952 : (List.range' 1952 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1968 : (List.range' 1968 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1984 : (List.range' 1984 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2000 : (List.range' 2000 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2016 : (List.range' 2016 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle2032 : (List.range' 2032 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
theorem checkRegionReliefCacheAngle7 (a : Nat) (lo : 1792≤a) (hi : a<2048) : RecordCache.checkAngle a=true := by
  by_cases s1920 : a<1920
  ·
    by_cases s1856 : a<1856
    ·
      by_cases s1824 : a<1824
      ·
        by_cases s1808 : a<1808
        ·
          exact List.all_eq_true.mp reliefcacheangle1792 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1808 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1840 : a<1840
        ·
          exact List.all_eq_true.mp reliefcacheangle1824 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1888 : a<1888
      ·
        by_cases s1872 : a<1872
        ·
          exact List.all_eq_true.mp reliefcacheangle1856 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1872 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1904 : a<1904
        ·
          exact List.all_eq_true.mp reliefcacheangle1888 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1904 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1984 : a<1984
    ·
      by_cases s1952 : a<1952
      ·
        by_cases s1936 : a<1936
        ·
          exact List.all_eq_true.mp reliefcacheangle1920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1936 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1968 : a<1968
        ·
          exact List.all_eq_true.mp reliefcacheangle1952 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2016 : a<2016
      ·
        by_cases s2000 : a<2000
        ·
          exact List.all_eq_true.mp reliefcacheangle1984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2032 : a<2032
        ·
          exact List.all_eq_true.mp reliefcacheangle2016 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle2032 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
