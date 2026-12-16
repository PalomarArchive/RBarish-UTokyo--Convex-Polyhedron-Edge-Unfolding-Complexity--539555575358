module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge14040 : (List.range' 14040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14060 : (List.range' 14060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14080 : (List.range' 14080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14100 : (List.range' 14100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14120 : (List.range' 14120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14140 : (List.range' 14140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14160 : (List.range' 14160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14180 : (List.range' 14180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14200 : (List.range' 14200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14220 : (List.range' 14220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14240 : (List.range' 14240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14260 : (List.range' 14260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14280 : (List.range' 14280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14300 : (List.range' 14300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14320 : (List.range' 14320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14340 : (List.range' 14340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14360 : (List.range' 14360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14380 : (List.range' 14380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14400 : (List.range' 14400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14420 : (List.range' 14420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14440 : (List.range' 14440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14460 : (List.range' 14460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14480 : (List.range' 14480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14500 : (List.range' 14500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14520 : (List.range' 14520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14540 : (List.range' 14540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14560 : (List.range' 14560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge26 (a : Nat) (lo : 14040≤a) (hi : a<14580) : numericAngleCheck a=true := by
  by_cases s14300 : a<14300
  ·
    by_cases s14160 : a<14160
    ·
      by_cases s14100 : a<14100
      ·
        by_cases s14060 : a<14060
        ·
          exact List.all_eq_true.mp reliefangleedge14040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14080 : a<14080
          ·
            exact List.all_eq_true.mp reliefangleedge14060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14120 : a<14120
        ·
          exact List.all_eq_true.mp reliefangleedge14100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14140 : a<14140
          ·
            exact List.all_eq_true.mp reliefangleedge14120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14220 : a<14220
      ·
        by_cases s14180 : a<14180
        ·
          exact List.all_eq_true.mp reliefangleedge14160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14200 : a<14200
          ·
            exact List.all_eq_true.mp reliefangleedge14180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14260 : a<14260
        ·
          by_cases s14240 : a<14240
          ·
            exact List.all_eq_true.mp reliefangleedge14220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14280 : a<14280
          ·
            exact List.all_eq_true.mp reliefangleedge14260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14440 : a<14440
    ·
      by_cases s14360 : a<14360
      ·
        by_cases s14320 : a<14320
        ·
          exact List.all_eq_true.mp reliefangleedge14300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14340 : a<14340
          ·
            exact List.all_eq_true.mp reliefangleedge14320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14400 : a<14400
        ·
          by_cases s14380 : a<14380
          ·
            exact List.all_eq_true.mp reliefangleedge14360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14420 : a<14420
          ·
            exact List.all_eq_true.mp reliefangleedge14400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14500 : a<14500
      ·
        by_cases s14460 : a<14460
        ·
          exact List.all_eq_true.mp reliefangleedge14440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14480 : a<14480
          ·
            exact List.all_eq_true.mp reliefangleedge14460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14540 : a<14540
        ·
          by_cases s14520 : a<14520
          ·
            exact List.all_eq_true.mp reliefangleedge14500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14560 : a<14560
          ·
            exact List.all_eq_true.mp reliefangleedge14540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
