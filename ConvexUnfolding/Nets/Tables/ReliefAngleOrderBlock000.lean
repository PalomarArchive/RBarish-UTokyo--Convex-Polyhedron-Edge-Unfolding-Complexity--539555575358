module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder0 : (List.range' 0 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder20 : (List.range' 20 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder40 : (List.range' 40 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder60 : (List.range' 60 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder80 : (List.range' 80 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder100 : (List.range' 100 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder120 : (List.range' 120 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder140 : (List.range' 140 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder160 : (List.range' 160 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder180 : (List.range' 180 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder200 : (List.range' 200 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder220 : (List.range' 220 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder240 : (List.range' 240 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder260 : (List.range' 260 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder280 : (List.range' 280 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder300 : (List.range' 300 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder320 : (List.range' 320 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder340 : (List.range' 340 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder360 : (List.range' 360 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder380 : (List.range' 380 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder400 : (List.range' 400 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder0 (a : Nat) (lo : 0≤a) (hi : a<420) : numericOrderCheck a=true := by
  by_cases s200 : a<200
  ·
    by_cases s100 : a<100
    ·
      by_cases s40 : a<40
      ·
        by_cases s20 : a<20
        ·
          exact List.all_eq_true.mp reliefangleorder0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder20 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s60 : a<60
        ·
          exact List.all_eq_true.mp reliefangleorder40 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s80 : a<80
          ·
            exact List.all_eq_true.mp reliefangleorder60 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder80 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s140 : a<140
      ·
        by_cases s120 : a<120
        ·
          exact List.all_eq_true.mp reliefangleorder100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s160 : a<160
        ·
          exact List.all_eq_true.mp reliefangleorder140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s180 : a<180
          ·
            exact List.all_eq_true.mp reliefangleorder160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s300 : a<300
    ·
      by_cases s240 : a<240
      ·
        by_cases s220 : a<220
        ·
          exact List.all_eq_true.mp reliefangleorder200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s260 : a<260
        ·
          exact List.all_eq_true.mp reliefangleorder240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s280 : a<280
          ·
            exact List.all_eq_true.mp reliefangleorder260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s360 : a<360
      ·
        by_cases s320 : a<320
        ·
          exact List.all_eq_true.mp reliefangleorder300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s340 : a<340
          ·
            exact List.all_eq_true.mp reliefangleorder320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s380 : a<380
        ·
          exact List.all_eq_true.mp reliefangleorder360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s400 : a<400
          ·
            exact List.all_eq_true.mp reliefangleorder380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
