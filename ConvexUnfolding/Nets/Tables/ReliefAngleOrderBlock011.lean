module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder4620 : (List.range' 4620 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4640 : (List.range' 4640 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4660 : (List.range' 4660 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4680 : (List.range' 4680 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4700 : (List.range' 4700 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4720 : (List.range' 4720 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4740 : (List.range' 4740 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4760 : (List.range' 4760 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4780 : (List.range' 4780 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4800 : (List.range' 4800 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4820 : (List.range' 4820 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4840 : (List.range' 4840 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4860 : (List.range' 4860 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4880 : (List.range' 4880 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4900 : (List.range' 4900 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4920 : (List.range' 4920 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4940 : (List.range' 4940 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4960 : (List.range' 4960 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder4980 : (List.range' 4980 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5000 : (List.range' 5000 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5020 : (List.range' 5020 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder11 (a : Nat) (lo : 4620≤a) (hi : a<5040) : numericOrderCheck a=true := by
  by_cases s4820 : a<4820
  ·
    by_cases s4720 : a<4720
    ·
      by_cases s4660 : a<4660
      ·
        by_cases s4640 : a<4640
        ·
          exact List.all_eq_true.mp reliefangleorder4620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder4640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4680 : a<4680
        ·
          exact List.all_eq_true.mp reliefangleorder4660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4700 : a<4700
          ·
            exact List.all_eq_true.mp reliefangleorder4680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder4700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4760 : a<4760
      ·
        by_cases s4740 : a<4740
        ·
          exact List.all_eq_true.mp reliefangleorder4720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder4740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4780 : a<4780
        ·
          exact List.all_eq_true.mp reliefangleorder4760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4800 : a<4800
          ·
            exact List.all_eq_true.mp reliefangleorder4780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder4800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4920 : a<4920
    ·
      by_cases s4860 : a<4860
      ·
        by_cases s4840 : a<4840
        ·
          exact List.all_eq_true.mp reliefangleorder4820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder4840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4880 : a<4880
        ·
          exact List.all_eq_true.mp reliefangleorder4860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4900 : a<4900
          ·
            exact List.all_eq_true.mp reliefangleorder4880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder4900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4980 : a<4980
      ·
        by_cases s4940 : a<4940
        ·
          exact List.all_eq_true.mp reliefangleorder4920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4960 : a<4960
          ·
            exact List.all_eq_true.mp reliefangleorder4940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder4960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5000 : a<5000
        ·
          exact List.all_eq_true.mp reliefangleorder4980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5020 : a<5020
          ·
            exact List.all_eq_true.mp reliefangleorder5000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
