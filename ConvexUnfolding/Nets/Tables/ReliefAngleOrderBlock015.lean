module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder6300 : (List.range' 6300 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6320 : (List.range' 6320 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6340 : (List.range' 6340 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6360 : (List.range' 6360 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6380 : (List.range' 6380 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6400 : (List.range' 6400 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6420 : (List.range' 6420 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6440 : (List.range' 6440 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6460 : (List.range' 6460 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6480 : (List.range' 6480 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6500 : (List.range' 6500 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6520 : (List.range' 6520 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6540 : (List.range' 6540 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6560 : (List.range' 6560 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6580 : (List.range' 6580 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6600 : (List.range' 6600 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6620 : (List.range' 6620 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6640 : (List.range' 6640 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6660 : (List.range' 6660 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6680 : (List.range' 6680 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6700 : (List.range' 6700 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder15 (a : Nat) (lo : 6300≤a) (hi : a<6720) : numericOrderCheck a=true := by
  by_cases s6500 : a<6500
  ·
    by_cases s6400 : a<6400
    ·
      by_cases s6340 : a<6340
      ·
        by_cases s6320 : a<6320
        ·
          exact List.all_eq_true.mp reliefangleorder6300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder6320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6360 : a<6360
        ·
          exact List.all_eq_true.mp reliefangleorder6340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6380 : a<6380
          ·
            exact List.all_eq_true.mp reliefangleorder6360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6440 : a<6440
      ·
        by_cases s6420 : a<6420
        ·
          exact List.all_eq_true.mp reliefangleorder6400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder6420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6460 : a<6460
        ·
          exact List.all_eq_true.mp reliefangleorder6440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6480 : a<6480
          ·
            exact List.all_eq_true.mp reliefangleorder6460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6600 : a<6600
    ·
      by_cases s6540 : a<6540
      ·
        by_cases s6520 : a<6520
        ·
          exact List.all_eq_true.mp reliefangleorder6500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder6520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6560 : a<6560
        ·
          exact List.all_eq_true.mp reliefangleorder6540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6580 : a<6580
          ·
            exact List.all_eq_true.mp reliefangleorder6560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6660 : a<6660
      ·
        by_cases s6620 : a<6620
        ·
          exact List.all_eq_true.mp reliefangleorder6600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6640 : a<6640
          ·
            exact List.all_eq_true.mp reliefangleorder6620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6680 : a<6680
        ·
          exact List.all_eq_true.mp reliefangleorder6660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6700 : a<6700
          ·
            exact List.all_eq_true.mp reliefangleorder6680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
