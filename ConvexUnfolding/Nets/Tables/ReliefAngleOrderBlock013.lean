module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder5460 : (List.range' 5460 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5480 : (List.range' 5480 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5500 : (List.range' 5500 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5520 : (List.range' 5520 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5540 : (List.range' 5540 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5560 : (List.range' 5560 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5580 : (List.range' 5580 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5600 : (List.range' 5600 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5620 : (List.range' 5620 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5640 : (List.range' 5640 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5660 : (List.range' 5660 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5680 : (List.range' 5680 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5700 : (List.range' 5700 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5720 : (List.range' 5720 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5740 : (List.range' 5740 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5760 : (List.range' 5760 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5780 : (List.range' 5780 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5800 : (List.range' 5800 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5820 : (List.range' 5820 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5840 : (List.range' 5840 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5860 : (List.range' 5860 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder13 (a : Nat) (lo : 5460≤a) (hi : a<5880) : numericOrderCheck a=true := by
  by_cases s5660 : a<5660
  ·
    by_cases s5560 : a<5560
    ·
      by_cases s5500 : a<5500
      ·
        by_cases s5480 : a<5480
        ·
          exact List.all_eq_true.mp reliefangleorder5460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder5480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5520 : a<5520
        ·
          exact List.all_eq_true.mp reliefangleorder5500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5540 : a<5540
          ·
            exact List.all_eq_true.mp reliefangleorder5520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5600 : a<5600
      ·
        by_cases s5580 : a<5580
        ·
          exact List.all_eq_true.mp reliefangleorder5560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder5580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5620 : a<5620
        ·
          exact List.all_eq_true.mp reliefangleorder5600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5640 : a<5640
          ·
            exact List.all_eq_true.mp reliefangleorder5620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5760 : a<5760
    ·
      by_cases s5700 : a<5700
      ·
        by_cases s5680 : a<5680
        ·
          exact List.all_eq_true.mp reliefangleorder5660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder5680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5720 : a<5720
        ·
          exact List.all_eq_true.mp reliefangleorder5700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5740 : a<5740
          ·
            exact List.all_eq_true.mp reliefangleorder5720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5820 : a<5820
      ·
        by_cases s5780 : a<5780
        ·
          exact List.all_eq_true.mp reliefangleorder5760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5800 : a<5800
          ·
            exact List.all_eq_true.mp reliefangleorder5780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5840 : a<5840
        ·
          exact List.all_eq_true.mp reliefangleorder5820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5860 : a<5860
          ·
            exact List.all_eq_true.mp reliefangleorder5840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
