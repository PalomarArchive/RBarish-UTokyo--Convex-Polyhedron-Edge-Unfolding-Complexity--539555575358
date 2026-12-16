module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge15120 : (List.range' 15120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15140 : (List.range' 15140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15160 : (List.range' 15160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15180 : (List.range' 15180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15200 : (List.range' 15200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15220 : (List.range' 15220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15240 : (List.range' 15240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15260 : (List.range' 15260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15280 : (List.range' 15280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15300 : (List.range' 15300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15320 : (List.range' 15320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15340 : (List.range' 15340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15360 : (List.range' 15360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15380 : (List.range' 15380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15400 : (List.range' 15400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15420 : (List.range' 15420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15440 : (List.range' 15440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15460 : (List.range' 15460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15480 : (List.range' 15480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15500 : (List.range' 15500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15520 : (List.range' 15520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15540 : (List.range' 15540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15560 : (List.range' 15560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15580 : (List.range' 15580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15600 : (List.range' 15600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15620 : (List.range' 15620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15640 : (List.range' 15640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge28 (a : Nat) (lo : 15120≤a) (hi : a<15660) : numericAngleCheck a=true := by
  by_cases s15380 : a<15380
  ·
    by_cases s15240 : a<15240
    ·
      by_cases s15180 : a<15180
      ·
        by_cases s15140 : a<15140
        ·
          exact List.all_eq_true.mp reliefangleedge15120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15160 : a<15160
          ·
            exact List.all_eq_true.mp reliefangleedge15140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15200 : a<15200
        ·
          exact List.all_eq_true.mp reliefangleedge15180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15220 : a<15220
          ·
            exact List.all_eq_true.mp reliefangleedge15200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15300 : a<15300
      ·
        by_cases s15260 : a<15260
        ·
          exact List.all_eq_true.mp reliefangleedge15240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15280 : a<15280
          ·
            exact List.all_eq_true.mp reliefangleedge15260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15340 : a<15340
        ·
          by_cases s15320 : a<15320
          ·
            exact List.all_eq_true.mp reliefangleedge15300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15360 : a<15360
          ·
            exact List.all_eq_true.mp reliefangleedge15340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s15520 : a<15520
    ·
      by_cases s15440 : a<15440
      ·
        by_cases s15400 : a<15400
        ·
          exact List.all_eq_true.mp reliefangleedge15380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15420 : a<15420
          ·
            exact List.all_eq_true.mp reliefangleedge15400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15480 : a<15480
        ·
          by_cases s15460 : a<15460
          ·
            exact List.all_eq_true.mp reliefangleedge15440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15500 : a<15500
          ·
            exact List.all_eq_true.mp reliefangleedge15480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15580 : a<15580
      ·
        by_cases s15540 : a<15540
        ·
          exact List.all_eq_true.mp reliefangleedge15520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15560 : a<15560
          ·
            exact List.all_eq_true.mp reliefangleedge15540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15620 : a<15620
        ·
          by_cases s15600 : a<15600
          ·
            exact List.all_eq_true.mp reliefangleedge15580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15640 : a<15640
          ·
            exact List.all_eq_true.mp reliefangleedge15620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
