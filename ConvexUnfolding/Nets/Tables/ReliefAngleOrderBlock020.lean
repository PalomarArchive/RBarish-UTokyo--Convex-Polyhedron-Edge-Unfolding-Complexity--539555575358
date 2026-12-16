module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder8400 : (List.range' 8400 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8420 : (List.range' 8420 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8440 : (List.range' 8440 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8460 : (List.range' 8460 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8480 : (List.range' 8480 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8500 : (List.range' 8500 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8520 : (List.range' 8520 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8540 : (List.range' 8540 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8560 : (List.range' 8560 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8580 : (List.range' 8580 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8600 : (List.range' 8600 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8620 : (List.range' 8620 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8640 : (List.range' 8640 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8660 : (List.range' 8660 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8680 : (List.range' 8680 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8700 : (List.range' 8700 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8720 : (List.range' 8720 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8740 : (List.range' 8740 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8760 : (List.range' 8760 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8780 : (List.range' 8780 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder8800 : (List.range' 8800 19).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder20 (a : Nat) (lo : 8400≤a) (hi : a<8819) : numericOrderCheck a=true := by
  by_cases s8600 : a<8600
  ·
    by_cases s8500 : a<8500
    ·
      by_cases s8440 : a<8440
      ·
        by_cases s8420 : a<8420
        ·
          exact List.all_eq_true.mp reliefangleorder8400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder8420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8460 : a<8460
        ·
          exact List.all_eq_true.mp reliefangleorder8440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8480 : a<8480
          ·
            exact List.all_eq_true.mp reliefangleorder8460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder8480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8540 : a<8540
      ·
        by_cases s8520 : a<8520
        ·
          exact List.all_eq_true.mp reliefangleorder8500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder8520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8560 : a<8560
        ·
          exact List.all_eq_true.mp reliefangleorder8540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8580 : a<8580
          ·
            exact List.all_eq_true.mp reliefangleorder8560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder8580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8700 : a<8700
    ·
      by_cases s8640 : a<8640
      ·
        by_cases s8620 : a<8620
        ·
          exact List.all_eq_true.mp reliefangleorder8600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder8620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8660 : a<8660
        ·
          exact List.all_eq_true.mp reliefangleorder8640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8680 : a<8680
          ·
            exact List.all_eq_true.mp reliefangleorder8660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder8680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8760 : a<8760
      ·
        by_cases s8720 : a<8720
        ·
          exact List.all_eq_true.mp reliefangleorder8700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8740 : a<8740
          ·
            exact List.all_eq_true.mp reliefangleorder8720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder8740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8780 : a<8780
        ·
          exact List.all_eq_true.mp reliefangleorder8760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8800 : a<8800
          ·
            exact List.all_eq_true.mp reliefangleorder8780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder8800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
