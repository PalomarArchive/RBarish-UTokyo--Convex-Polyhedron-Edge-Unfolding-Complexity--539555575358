module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheangle1536 : (List.range' 1536 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1552 : (List.range' 1552 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1568 : (List.range' 1568 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1584 : (List.range' 1584 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1600 : (List.range' 1600 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1616 : (List.range' 1616 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1632 : (List.range' 1632 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1648 : (List.range' 1648 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1664 : (List.range' 1664 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1680 : (List.range' 1680 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1696 : (List.range' 1696 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1712 : (List.range' 1712 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1728 : (List.range' 1728 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1744 : (List.range' 1744 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1760 : (List.range' 1760 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle1776 : (List.range' 1776 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
theorem checkRegionReliefCacheAngle6 (a : Nat) (lo : 1536≤a) (hi : a<1792) : RecordCache.checkAngle a=true := by
  by_cases s1664 : a<1664
  ·
    by_cases s1600 : a<1600
    ·
      by_cases s1568 : a<1568
      ·
        by_cases s1552 : a<1552
        ·
          exact List.all_eq_true.mp reliefcacheangle1536 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1584 : a<1584
        ·
          exact List.all_eq_true.mp reliefcacheangle1568 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1584 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1632 : a<1632
      ·
        by_cases s1616 : a<1616
        ·
          exact List.all_eq_true.mp reliefcacheangle1600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1616 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1648 : a<1648
        ·
          exact List.all_eq_true.mp reliefcacheangle1632 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1728 : a<1728
    ·
      by_cases s1696 : a<1696
      ·
        by_cases s1680 : a<1680
        ·
          exact List.all_eq_true.mp reliefcacheangle1664 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1712 : a<1712
        ·
          exact List.all_eq_true.mp reliefcacheangle1696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1760 : a<1760
      ·
        by_cases s1744 : a<1744
        ·
          exact List.all_eq_true.mp reliefcacheangle1728 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1776 : a<1776
        ·
          exact List.all_eq_true.mp reliefcacheangle1760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle1776 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
