module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder5040 : (List.range' 5040 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5060 : (List.range' 5060 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5080 : (List.range' 5080 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5100 : (List.range' 5100 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5120 : (List.range' 5120 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5140 : (List.range' 5140 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5160 : (List.range' 5160 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5180 : (List.range' 5180 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5200 : (List.range' 5200 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5220 : (List.range' 5220 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5240 : (List.range' 5240 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5260 : (List.range' 5260 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5280 : (List.range' 5280 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5300 : (List.range' 5300 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5320 : (List.range' 5320 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5340 : (List.range' 5340 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5360 : (List.range' 5360 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5380 : (List.range' 5380 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5400 : (List.range' 5400 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5420 : (List.range' 5420 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5440 : (List.range' 5440 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder12 (a : Nat) (lo : 5040≤a) (hi : a<5460) : numericOrderCheck a=true := by
  by_cases s5240 : a<5240
  ·
    by_cases s5140 : a<5140
    ·
      by_cases s5080 : a<5080
      ·
        by_cases s5060 : a<5060
        ·
          exact List.all_eq_true.mp reliefangleorder5040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder5060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5100 : a<5100
        ·
          exact List.all_eq_true.mp reliefangleorder5080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5120 : a<5120
          ·
            exact List.all_eq_true.mp reliefangleorder5100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5180 : a<5180
      ·
        by_cases s5160 : a<5160
        ·
          exact List.all_eq_true.mp reliefangleorder5140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder5160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5200 : a<5200
        ·
          exact List.all_eq_true.mp reliefangleorder5180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5220 : a<5220
          ·
            exact List.all_eq_true.mp reliefangleorder5200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5340 : a<5340
    ·
      by_cases s5280 : a<5280
      ·
        by_cases s5260 : a<5260
        ·
          exact List.all_eq_true.mp reliefangleorder5240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder5260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5300 : a<5300
        ·
          exact List.all_eq_true.mp reliefangleorder5280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5320 : a<5320
          ·
            exact List.all_eq_true.mp reliefangleorder5300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5400 : a<5400
      ·
        by_cases s5360 : a<5360
        ·
          exact List.all_eq_true.mp reliefangleorder5340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5380 : a<5380
          ·
            exact List.all_eq_true.mp reliefangleorder5360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5420 : a<5420
        ·
          exact List.all_eq_true.mp reliefangleorder5400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5440 : a<5440
          ·
            exact List.all_eq_true.mp reliefangleorder5420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
