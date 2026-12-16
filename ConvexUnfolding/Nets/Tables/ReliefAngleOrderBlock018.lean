module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder7560 : (List.range' 7560 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7580 : (List.range' 7580 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7600 : (List.range' 7600 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7620 : (List.range' 7620 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7640 : (List.range' 7640 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7660 : (List.range' 7660 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7680 : (List.range' 7680 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7700 : (List.range' 7700 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7720 : (List.range' 7720 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7740 : (List.range' 7740 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7760 : (List.range' 7760 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7780 : (List.range' 7780 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7800 : (List.range' 7800 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7820 : (List.range' 7820 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7840 : (List.range' 7840 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7860 : (List.range' 7860 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7880 : (List.range' 7880 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7900 : (List.range' 7900 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7920 : (List.range' 7920 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7940 : (List.range' 7940 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7960 : (List.range' 7960 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder18 (a : Nat) (lo : 7560≤a) (hi : a<7980) : numericOrderCheck a=true := by
  by_cases s7760 : a<7760
  ·
    by_cases s7660 : a<7660
    ·
      by_cases s7600 : a<7600
      ·
        by_cases s7580 : a<7580
        ·
          exact List.all_eq_true.mp reliefangleorder7560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder7580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7620 : a<7620
        ·
          exact List.all_eq_true.mp reliefangleorder7600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7640 : a<7640
          ·
            exact List.all_eq_true.mp reliefangleorder7620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7700 : a<7700
      ·
        by_cases s7680 : a<7680
        ·
          exact List.all_eq_true.mp reliefangleorder7660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder7680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7720 : a<7720
        ·
          exact List.all_eq_true.mp reliefangleorder7700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7740 : a<7740
          ·
            exact List.all_eq_true.mp reliefangleorder7720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7860 : a<7860
    ·
      by_cases s7800 : a<7800
      ·
        by_cases s7780 : a<7780
        ·
          exact List.all_eq_true.mp reliefangleorder7760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder7780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7820 : a<7820
        ·
          exact List.all_eq_true.mp reliefangleorder7800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7840 : a<7840
          ·
            exact List.all_eq_true.mp reliefangleorder7820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7920 : a<7920
      ·
        by_cases s7880 : a<7880
        ·
          exact List.all_eq_true.mp reliefangleorder7860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7900 : a<7900
          ·
            exact List.all_eq_true.mp reliefangleorder7880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7940 : a<7940
        ·
          exact List.all_eq_true.mp reliefangleorder7920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7960 : a<7960
          ·
            exact List.all_eq_true.mp reliefangleorder7940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
