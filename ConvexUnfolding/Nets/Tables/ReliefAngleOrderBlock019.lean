module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder7980 : (List.range' 7980 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8000 : (List.range' 8000 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8020 : (List.range' 8020 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8040 : (List.range' 8040 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8060 : (List.range' 8060 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8080 : (List.range' 8080 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8100 : (List.range' 8100 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8120 : (List.range' 8120 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8140 : (List.range' 8140 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8160 : (List.range' 8160 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8180 : (List.range' 8180 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8200 : (List.range' 8200 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8220 : (List.range' 8220 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8240 : (List.range' 8240 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8260 : (List.range' 8260 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8280 : (List.range' 8280 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8300 : (List.range' 8300 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8320 : (List.range' 8320 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8340 : (List.range' 8340 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8360 : (List.range' 8360 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8380 : (List.range' 8380 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder19 (a : Nat) (lo : 7980≤a) (hi : a<8400) : numericOrderCheck a=true := by
  by_cases s8180 : a<8180
  ·
    by_cases s8080 : a<8080
    ·
      by_cases s8020 : a<8020
      ·
        by_cases s8000 : a<8000
        ·
          exact List.all_eq_true.mp reliefangleorder7980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder8000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8040 : a<8040
        ·
          exact List.all_eq_true.mp reliefangleorder8020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8060 : a<8060
          ·
            exact List.all_eq_true.mp reliefangleorder8040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder8060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8120 : a<8120
      ·
        by_cases s8100 : a<8100
        ·
          exact List.all_eq_true.mp reliefangleorder8080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder8100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8140 : a<8140
        ·
          exact List.all_eq_true.mp reliefangleorder8120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8160 : a<8160
          ·
            exact List.all_eq_true.mp reliefangleorder8140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder8160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8280 : a<8280
    ·
      by_cases s8220 : a<8220
      ·
        by_cases s8200 : a<8200
        ·
          exact List.all_eq_true.mp reliefangleorder8180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder8200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8240 : a<8240
        ·
          exact List.all_eq_true.mp reliefangleorder8220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8260 : a<8260
          ·
            exact List.all_eq_true.mp reliefangleorder8240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder8260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8340 : a<8340
      ·
        by_cases s8300 : a<8300
        ·
          exact List.all_eq_true.mp reliefangleorder8280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8320 : a<8320
          ·
            exact List.all_eq_true.mp reliefangleorder8300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder8320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8360 : a<8360
        ·
          exact List.all_eq_true.mp reliefangleorder8340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8380 : a<8380
          ·
            exact List.all_eq_true.mp reliefangleorder8360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder8380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
