module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder5880 : (List.range' 5880 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5900 : (List.range' 5900 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5920 : (List.range' 5920 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5940 : (List.range' 5940 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5960 : (List.range' 5960 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder5980 : (List.range' 5980 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6000 : (List.range' 6000 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6020 : (List.range' 6020 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6040 : (List.range' 6040 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6060 : (List.range' 6060 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6080 : (List.range' 6080 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6100 : (List.range' 6100 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6120 : (List.range' 6120 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6140 : (List.range' 6140 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6160 : (List.range' 6160 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6180 : (List.range' 6180 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6200 : (List.range' 6200 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6220 : (List.range' 6220 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6240 : (List.range' 6240 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6260 : (List.range' 6260 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder6280 : (List.range' 6280 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder14 (a : Nat) (lo : 5880≤a) (hi : a<6300) : numericOrderCheck a=true := by
  by_cases s6080 : a<6080
  ·
    by_cases s5980 : a<5980
    ·
      by_cases s5920 : a<5920
      ·
        by_cases s5900 : a<5900
        ·
          exact List.all_eq_true.mp reliefangleorder5880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder5900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5940 : a<5940
        ·
          exact List.all_eq_true.mp reliefangleorder5920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5960 : a<5960
          ·
            exact List.all_eq_true.mp reliefangleorder5940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder5960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6020 : a<6020
      ·
        by_cases s6000 : a<6000
        ·
          exact List.all_eq_true.mp reliefangleorder5980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder6000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6040 : a<6040
        ·
          exact List.all_eq_true.mp reliefangleorder6020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6060 : a<6060
          ·
            exact List.all_eq_true.mp reliefangleorder6040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6180 : a<6180
    ·
      by_cases s6120 : a<6120
      ·
        by_cases s6100 : a<6100
        ·
          exact List.all_eq_true.mp reliefangleorder6080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder6100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6140 : a<6140
        ·
          exact List.all_eq_true.mp reliefangleorder6120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6160 : a<6160
          ·
            exact List.all_eq_true.mp reliefangleorder6140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6240 : a<6240
      ·
        by_cases s6200 : a<6200
        ·
          exact List.all_eq_true.mp reliefangleorder6180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6220 : a<6220
          ·
            exact List.all_eq_true.mp reliefangleorder6200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6260 : a<6260
        ·
          exact List.all_eq_true.mp reliefangleorder6240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6280 : a<6280
          ·
            exact List.all_eq_true.mp reliefangleorder6260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder6280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
