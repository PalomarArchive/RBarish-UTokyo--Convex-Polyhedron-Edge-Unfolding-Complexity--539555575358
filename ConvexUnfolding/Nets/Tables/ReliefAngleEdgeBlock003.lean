module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge1620 : (List.range' 1620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1640 : (List.range' 1640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1660 : (List.range' 1660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1680 : (List.range' 1680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1700 : (List.range' 1700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1720 : (List.range' 1720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1740 : (List.range' 1740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1760 : (List.range' 1760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1780 : (List.range' 1780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1800 : (List.range' 1800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1820 : (List.range' 1820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1840 : (List.range' 1840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1860 : (List.range' 1860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1880 : (List.range' 1880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1900 : (List.range' 1900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1920 : (List.range' 1920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1940 : (List.range' 1940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1960 : (List.range' 1960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1980 : (List.range' 1980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2000 : (List.range' 2000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2020 : (List.range' 2020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2040 : (List.range' 2040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2060 : (List.range' 2060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2080 : (List.range' 2080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2100 : (List.range' 2100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2120 : (List.range' 2120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2140 : (List.range' 2140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge3 (a : Nat) (lo : 1620≤a) (hi : a<2160) : numericAngleCheck a=true := by
  by_cases s1880 : a<1880
  ·
    by_cases s1740 : a<1740
    ·
      by_cases s1680 : a<1680
      ·
        by_cases s1640 : a<1640
        ·
          exact List.all_eq_true.mp reliefangleedge1620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1660 : a<1660
          ·
            exact List.all_eq_true.mp reliefangleedge1640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1700 : a<1700
        ·
          exact List.all_eq_true.mp reliefangleedge1680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1720 : a<1720
          ·
            exact List.all_eq_true.mp reliefangleedge1700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1800 : a<1800
      ·
        by_cases s1760 : a<1760
        ·
          exact List.all_eq_true.mp reliefangleedge1740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1780 : a<1780
          ·
            exact List.all_eq_true.mp reliefangleedge1760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1840 : a<1840
        ·
          by_cases s1820 : a<1820
          ·
            exact List.all_eq_true.mp reliefangleedge1800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1860 : a<1860
          ·
            exact List.all_eq_true.mp reliefangleedge1840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2020 : a<2020
    ·
      by_cases s1940 : a<1940
      ·
        by_cases s1900 : a<1900
        ·
          exact List.all_eq_true.mp reliefangleedge1880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1920 : a<1920
          ·
            exact List.all_eq_true.mp reliefangleedge1900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1980 : a<1980
        ·
          by_cases s1960 : a<1960
          ·
            exact List.all_eq_true.mp reliefangleedge1940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2000 : a<2000
          ·
            exact List.all_eq_true.mp reliefangleedge1980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2080 : a<2080
      ·
        by_cases s2040 : a<2040
        ·
          exact List.all_eq_true.mp reliefangleedge2020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2060 : a<2060
          ·
            exact List.all_eq_true.mp reliefangleedge2040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2120 : a<2120
        ·
          by_cases s2100 : a<2100
          ·
            exact List.all_eq_true.mp reliefangleedge2080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2140 : a<2140
          ·
            exact List.all_eq_true.mp reliefangleedge2120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
