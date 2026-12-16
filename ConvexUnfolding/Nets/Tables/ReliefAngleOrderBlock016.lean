module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder6720 : (List.range' 6720 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6740 : (List.range' 6740 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6760 : (List.range' 6760 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6780 : (List.range' 6780 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6800 : (List.range' 6800 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6820 : (List.range' 6820 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6840 : (List.range' 6840 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6860 : (List.range' 6860 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6880 : (List.range' 6880 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6900 : (List.range' 6900 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6920 : (List.range' 6920 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6940 : (List.range' 6940 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6960 : (List.range' 6960 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6980 : (List.range' 6980 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7000 : (List.range' 7000 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7020 : (List.range' 7020 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7040 : (List.range' 7040 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7060 : (List.range' 7060 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7080 : (List.range' 7080 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7100 : (List.range' 7100 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder7120 : (List.range' 7120 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder16 (a : Nat) (lo : 6720≤a) (hi : a<7140) : numericOrderCheck a=true := by
  by_cases s6920 : a<6920
  ·
    by_cases s6820 : a<6820
    ·
      by_cases s6760 : a<6760
      ·
        by_cases s6740 : a<6740
        ·
          exact List.all_eq_true.mp reliefangleorder6720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder6740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6780 : a<6780
        ·
          exact List.all_eq_true.mp reliefangleorder6760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6800 : a<6800
          ·
            exact List.all_eq_true.mp reliefangleorder6780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6860 : a<6860
      ·
        by_cases s6840 : a<6840
        ·
          exact List.all_eq_true.mp reliefangleorder6820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder6840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6880 : a<6880
        ·
          exact List.all_eq_true.mp reliefangleorder6860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6900 : a<6900
          ·
            exact List.all_eq_true.mp reliefangleorder6880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7020 : a<7020
    ·
      by_cases s6960 : a<6960
      ·
        by_cases s6940 : a<6940
        ·
          exact List.all_eq_true.mp reliefangleorder6920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder6940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6980 : a<6980
        ·
          exact List.all_eq_true.mp reliefangleorder6960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7000 : a<7000
          ·
            exact List.all_eq_true.mp reliefangleorder6980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7080 : a<7080
      ·
        by_cases s7040 : a<7040
        ·
          exact List.all_eq_true.mp reliefangleorder7020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7060 : a<7060
          ·
            exact List.all_eq_true.mp reliefangleorder7040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7100 : a<7100
        ·
          exact List.all_eq_true.mp reliefangleorder7080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7120 : a<7120
          ·
            exact List.all_eq_true.mp reliefangleorder7100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder7120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
