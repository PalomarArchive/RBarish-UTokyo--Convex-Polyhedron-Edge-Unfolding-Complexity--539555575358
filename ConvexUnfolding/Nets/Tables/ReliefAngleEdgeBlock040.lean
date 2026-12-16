module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge21600 : (List.range' 21600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21620 : (List.range' 21620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21640 : (List.range' 21640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21660 : (List.range' 21660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21680 : (List.range' 21680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21700 : (List.range' 21700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21720 : (List.range' 21720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21740 : (List.range' 21740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21760 : (List.range' 21760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21780 : (List.range' 21780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21800 : (List.range' 21800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21820 : (List.range' 21820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21840 : (List.range' 21840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21860 : (List.range' 21860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21880 : (List.range' 21880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21900 : (List.range' 21900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21920 : (List.range' 21920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21940 : (List.range' 21940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21960 : (List.range' 21960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21980 : (List.range' 21980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22000 : (List.range' 22000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22020 : (List.range' 22020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22040 : (List.range' 22040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22060 : (List.range' 22060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22080 : (List.range' 22080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22100 : (List.range' 22100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22120 : (List.range' 22120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge40 (a : Nat) (lo : 21600≤a) (hi : a<22140) : numericAngleCheck a=true := by
  by_cases s21860 : a<21860
  ·
    by_cases s21720 : a<21720
    ·
      by_cases s21660 : a<21660
      ·
        by_cases s21620 : a<21620
        ·
          exact List.all_eq_true.mp reliefangleedge21600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21640 : a<21640
          ·
            exact List.all_eq_true.mp reliefangleedge21620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21680 : a<21680
        ·
          exact List.all_eq_true.mp reliefangleedge21660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21700 : a<21700
          ·
            exact List.all_eq_true.mp reliefangleedge21680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s21780 : a<21780
      ·
        by_cases s21740 : a<21740
        ·
          exact List.all_eq_true.mp reliefangleedge21720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21760 : a<21760
          ·
            exact List.all_eq_true.mp reliefangleedge21740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21820 : a<21820
        ·
          by_cases s21800 : a<21800
          ·
            exact List.all_eq_true.mp reliefangleedge21780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21840 : a<21840
          ·
            exact List.all_eq_true.mp reliefangleedge21820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s22000 : a<22000
    ·
      by_cases s21920 : a<21920
      ·
        by_cases s21880 : a<21880
        ·
          exact List.all_eq_true.mp reliefangleedge21860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21900 : a<21900
          ·
            exact List.all_eq_true.mp reliefangleedge21880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21960 : a<21960
        ·
          by_cases s21940 : a<21940
          ·
            exact List.all_eq_true.mp reliefangleedge21920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21980 : a<21980
          ·
            exact List.all_eq_true.mp reliefangleedge21960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s22060 : a<22060
      ·
        by_cases s22020 : a<22020
        ·
          exact List.all_eq_true.mp reliefangleedge22000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22040 : a<22040
          ·
            exact List.all_eq_true.mp reliefangleedge22020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22100 : a<22100
        ·
          by_cases s22080 : a<22080
          ·
            exact List.all_eq_true.mp reliefangleedge22060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22120 : a<22120
          ·
            exact List.all_eq_true.mp reliefangleedge22100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
