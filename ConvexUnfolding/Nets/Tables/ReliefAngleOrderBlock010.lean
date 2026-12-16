module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder4200 : (List.range' 4200 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4220 : (List.range' 4220 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4240 : (List.range' 4240 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4260 : (List.range' 4260 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4280 : (List.range' 4280 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4300 : (List.range' 4300 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4320 : (List.range' 4320 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4340 : (List.range' 4340 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4360 : (List.range' 4360 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4380 : (List.range' 4380 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4400 : (List.range' 4400 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4420 : (List.range' 4420 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4440 : (List.range' 4440 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4460 : (List.range' 4460 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4480 : (List.range' 4480 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4500 : (List.range' 4500 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4520 : (List.range' 4520 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4540 : (List.range' 4540 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4560 : (List.range' 4560 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4580 : (List.range' 4580 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4600 : (List.range' 4600 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder10 (a : Nat) (lo : 4200≤a) (hi : a<4620) : numericOrderCheck a=true := by
  by_cases s4400 : a<4400
  ·
    by_cases s4300 : a<4300
    ·
      by_cases s4240 : a<4240
      ·
        by_cases s4220 : a<4220
        ·
          exact List.all_eq_true.mp reliefangleorder4200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder4220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4260 : a<4260
        ·
          exact List.all_eq_true.mp reliefangleorder4240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4280 : a<4280
          ·
            exact List.all_eq_true.mp reliefangleorder4260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder4280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4340 : a<4340
      ·
        by_cases s4320 : a<4320
        ·
          exact List.all_eq_true.mp reliefangleorder4300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder4320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4360 : a<4360
        ·
          exact List.all_eq_true.mp reliefangleorder4340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4380 : a<4380
          ·
            exact List.all_eq_true.mp reliefangleorder4360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder4380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4500 : a<4500
    ·
      by_cases s4440 : a<4440
      ·
        by_cases s4420 : a<4420
        ·
          exact List.all_eq_true.mp reliefangleorder4400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder4420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4460 : a<4460
        ·
          exact List.all_eq_true.mp reliefangleorder4440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4480 : a<4480
          ·
            exact List.all_eq_true.mp reliefangleorder4460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder4480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4560 : a<4560
      ·
        by_cases s4520 : a<4520
        ·
          exact List.all_eq_true.mp reliefangleorder4500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4540 : a<4540
          ·
            exact List.all_eq_true.mp reliefangleorder4520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder4540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4580 : a<4580
        ·
          exact List.all_eq_true.mp reliefangleorder4560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4600 : a<4600
          ·
            exact List.all_eq_true.mp reliefangleorder4580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder4600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
