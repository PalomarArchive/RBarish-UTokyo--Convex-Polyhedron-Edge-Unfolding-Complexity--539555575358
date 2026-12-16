module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge21060 : (List.range' 21060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21080 : (List.range' 21080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21100 : (List.range' 21100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21120 : (List.range' 21120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21140 : (List.range' 21140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21160 : (List.range' 21160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21180 : (List.range' 21180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21200 : (List.range' 21200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21220 : (List.range' 21220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21240 : (List.range' 21240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21260 : (List.range' 21260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21280 : (List.range' 21280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21300 : (List.range' 21300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21320 : (List.range' 21320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21340 : (List.range' 21340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21360 : (List.range' 21360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21380 : (List.range' 21380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21400 : (List.range' 21400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21420 : (List.range' 21420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21440 : (List.range' 21440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21460 : (List.range' 21460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21480 : (List.range' 21480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21500 : (List.range' 21500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21520 : (List.range' 21520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21540 : (List.range' 21540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21560 : (List.range' 21560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge21580 : (List.range' 21580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge39 (a : Nat) (lo : 21060≤a) (hi : a<21600) : numericAngleCheck a=true := by
  by_cases s21320 : a<21320
  ·
    by_cases s21180 : a<21180
    ·
      by_cases s21120 : a<21120
      ·
        by_cases s21080 : a<21080
        ·
          exact List.all_eq_true.mp reliefangleedge21060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21100 : a<21100
          ·
            exact List.all_eq_true.mp reliefangleedge21080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21140 : a<21140
        ·
          exact List.all_eq_true.mp reliefangleedge21120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21160 : a<21160
          ·
            exact List.all_eq_true.mp reliefangleedge21140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s21240 : a<21240
      ·
        by_cases s21200 : a<21200
        ·
          exact List.all_eq_true.mp reliefangleedge21180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21220 : a<21220
          ·
            exact List.all_eq_true.mp reliefangleedge21200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21280 : a<21280
        ·
          by_cases s21260 : a<21260
          ·
            exact List.all_eq_true.mp reliefangleedge21240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21300 : a<21300
          ·
            exact List.all_eq_true.mp reliefangleedge21280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s21460 : a<21460
    ·
      by_cases s21380 : a<21380
      ·
        by_cases s21340 : a<21340
        ·
          exact List.all_eq_true.mp reliefangleedge21320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21360 : a<21360
          ·
            exact List.all_eq_true.mp reliefangleedge21340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21420 : a<21420
        ·
          by_cases s21400 : a<21400
          ·
            exact List.all_eq_true.mp reliefangleedge21380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21440 : a<21440
          ·
            exact List.all_eq_true.mp reliefangleedge21420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s21520 : a<21520
      ·
        by_cases s21480 : a<21480
        ·
          exact List.all_eq_true.mp reliefangleedge21460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21500 : a<21500
          ·
            exact List.all_eq_true.mp reliefangleedge21480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21560 : a<21560
        ·
          by_cases s21540 : a<21540
          ·
            exact List.all_eq_true.mp reliefangleedge21520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21580 : a<21580
          ·
            exact List.all_eq_true.mp reliefangleedge21560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge21580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
