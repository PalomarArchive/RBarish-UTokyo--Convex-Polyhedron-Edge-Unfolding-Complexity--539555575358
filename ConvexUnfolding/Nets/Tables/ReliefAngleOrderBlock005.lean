module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder2100 : (List.range' 2100 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2120 : (List.range' 2120 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2140 : (List.range' 2140 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2160 : (List.range' 2160 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2180 : (List.range' 2180 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2200 : (List.range' 2200 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2220 : (List.range' 2220 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2240 : (List.range' 2240 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2260 : (List.range' 2260 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2280 : (List.range' 2280 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2300 : (List.range' 2300 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2320 : (List.range' 2320 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2340 : (List.range' 2340 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2360 : (List.range' 2360 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2380 : (List.range' 2380 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2400 : (List.range' 2400 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2420 : (List.range' 2420 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2440 : (List.range' 2440 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2460 : (List.range' 2460 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2480 : (List.range' 2480 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder2500 : (List.range' 2500 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder5 (a : Nat) (lo : 2100≤a) (hi : a<2520) : numericOrderCheck a=true := by
  by_cases s2300 : a<2300
  ·
    by_cases s2200 : a<2200
    ·
      by_cases s2140 : a<2140
      ·
        by_cases s2120 : a<2120
        ·
          exact List.all_eq_true.mp reliefangleorder2100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder2120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2160 : a<2160
        ·
          exact List.all_eq_true.mp reliefangleorder2140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2180 : a<2180
          ·
            exact List.all_eq_true.mp reliefangleorder2160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder2180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2240 : a<2240
      ·
        by_cases s2220 : a<2220
        ·
          exact List.all_eq_true.mp reliefangleorder2200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder2220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2260 : a<2260
        ·
          exact List.all_eq_true.mp reliefangleorder2240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2280 : a<2280
          ·
            exact List.all_eq_true.mp reliefangleorder2260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder2280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2400 : a<2400
    ·
      by_cases s2340 : a<2340
      ·
        by_cases s2320 : a<2320
        ·
          exact List.all_eq_true.mp reliefangleorder2300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder2320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2360 : a<2360
        ·
          exact List.all_eq_true.mp reliefangleorder2340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2380 : a<2380
          ·
            exact List.all_eq_true.mp reliefangleorder2360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder2380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2460 : a<2460
      ·
        by_cases s2420 : a<2420
        ·
          exact List.all_eq_true.mp reliefangleorder2400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2440 : a<2440
          ·
            exact List.all_eq_true.mp reliefangleorder2420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder2440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2480 : a<2480
        ·
          exact List.all_eq_true.mp reliefangleorder2460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2500 : a<2500
          ·
            exact List.all_eq_true.mp reliefangleorder2480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder2500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
