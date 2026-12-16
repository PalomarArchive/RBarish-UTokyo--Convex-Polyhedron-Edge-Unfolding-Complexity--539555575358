module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge24300 : (List.range' 24300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24320 : (List.range' 24320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24340 : (List.range' 24340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24360 : (List.range' 24360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24380 : (List.range' 24380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24400 : (List.range' 24400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24420 : (List.range' 24420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24440 : (List.range' 24440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24460 : (List.range' 24460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24480 : (List.range' 24480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24500 : (List.range' 24500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24520 : (List.range' 24520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24540 : (List.range' 24540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24560 : (List.range' 24560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24580 : (List.range' 24580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24600 : (List.range' 24600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24620 : (List.range' 24620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24640 : (List.range' 24640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24660 : (List.range' 24660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24680 : (List.range' 24680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24700 : (List.range' 24700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24720 : (List.range' 24720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24740 : (List.range' 24740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24760 : (List.range' 24760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24780 : (List.range' 24780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24800 : (List.range' 24800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24820 : (List.range' 24820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge45 (a : Nat) (lo : 24300≤a) (hi : a<24840) : numericAngleCheck a=true := by
  by_cases s24560 : a<24560
  ·
    by_cases s24420 : a<24420
    ·
      by_cases s24360 : a<24360
      ·
        by_cases s24320 : a<24320
        ·
          exact List.all_eq_true.mp reliefangleedge24300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24340 : a<24340
          ·
            exact List.all_eq_true.mp reliefangleedge24320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24380 : a<24380
        ·
          exact List.all_eq_true.mp reliefangleedge24360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24400 : a<24400
          ·
            exact List.all_eq_true.mp reliefangleedge24380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s24480 : a<24480
      ·
        by_cases s24440 : a<24440
        ·
          exact List.all_eq_true.mp reliefangleedge24420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24460 : a<24460
          ·
            exact List.all_eq_true.mp reliefangleedge24440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24520 : a<24520
        ·
          by_cases s24500 : a<24500
          ·
            exact List.all_eq_true.mp reliefangleedge24480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24540 : a<24540
          ·
            exact List.all_eq_true.mp reliefangleedge24520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s24700 : a<24700
    ·
      by_cases s24620 : a<24620
      ·
        by_cases s24580 : a<24580
        ·
          exact List.all_eq_true.mp reliefangleedge24560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24600 : a<24600
          ·
            exact List.all_eq_true.mp reliefangleedge24580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24660 : a<24660
        ·
          by_cases s24640 : a<24640
          ·
            exact List.all_eq_true.mp reliefangleedge24620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24680 : a<24680
          ·
            exact List.all_eq_true.mp reliefangleedge24660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s24760 : a<24760
      ·
        by_cases s24720 : a<24720
        ·
          exact List.all_eq_true.mp reliefangleedge24700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24740 : a<24740
          ·
            exact List.all_eq_true.mp reliefangleedge24720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24800 : a<24800
        ·
          by_cases s24780 : a<24780
          ·
            exact List.all_eq_true.mp reliefangleedge24760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24820 : a<24820
          ·
            exact List.all_eq_true.mp reliefangleedge24800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
