module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder7140 : (List.range' 7140 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7160 : (List.range' 7160 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7180 : (List.range' 7180 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7200 : (List.range' 7200 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7220 : (List.range' 7220 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7240 : (List.range' 7240 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7260 : (List.range' 7260 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7280 : (List.range' 7280 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7300 : (List.range' 7300 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7320 : (List.range' 7320 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7340 : (List.range' 7340 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7360 : (List.range' 7360 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7380 : (List.range' 7380 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7400 : (List.range' 7400 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7420 : (List.range' 7420 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7440 : (List.range' 7440 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7460 : (List.range' 7460 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7480 : (List.range' 7480 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7500 : (List.range' 7500 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7520 : (List.range' 7520 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7540 : (List.range' 7540 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder17 (a : Nat) (lo : 7140≤a) (hi : a<7560) : numericOrderCheck a=true := by
  by_cases s7340 : a<7340
  ·
    by_cases s7240 : a<7240
    ·
      by_cases s7180 : a<7180
      ·
        by_cases s7160 : a<7160
        ·
          exact List.all_eq_true.mp reliefangleorder7140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder7160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7200 : a<7200
        ·
          exact List.all_eq_true.mp reliefangleorder7180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7220 : a<7220
          ·
            exact List.all_eq_true.mp reliefangleorder7200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7280 : a<7280
      ·
        by_cases s7260 : a<7260
        ·
          exact List.all_eq_true.mp reliefangleorder7240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder7260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7300 : a<7300
        ·
          exact List.all_eq_true.mp reliefangleorder7280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7320 : a<7320
          ·
            exact List.all_eq_true.mp reliefangleorder7300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7440 : a<7440
    ·
      by_cases s7380 : a<7380
      ·
        by_cases s7360 : a<7360
        ·
          exact List.all_eq_true.mp reliefangleorder7340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder7360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7400 : a<7400
        ·
          exact List.all_eq_true.mp reliefangleorder7380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7420 : a<7420
          ·
            exact List.all_eq_true.mp reliefangleorder7400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7500 : a<7500
      ·
        by_cases s7460 : a<7460
        ·
          exact List.all_eq_true.mp reliefangleorder7440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7480 : a<7480
          ·
            exact List.all_eq_true.mp reliefangleorder7460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7520 : a<7520
        ·
          exact List.all_eq_true.mp reliefangleorder7500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7540 : a<7540
          ·
            exact List.all_eq_true.mp reliefangleorder7520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
