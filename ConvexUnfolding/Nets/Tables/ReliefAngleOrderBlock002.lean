module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder840 : (List.range' 840 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder860 : (List.range' 860 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder880 : (List.range' 880 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder900 : (List.range' 900 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder920 : (List.range' 920 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder940 : (List.range' 940 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder960 : (List.range' 960 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder980 : (List.range' 980 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1000 : (List.range' 1000 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1020 : (List.range' 1020 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1040 : (List.range' 1040 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1060 : (List.range' 1060 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1080 : (List.range' 1080 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1100 : (List.range' 1100 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1120 : (List.range' 1120 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1140 : (List.range' 1140 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1160 : (List.range' 1160 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1180 : (List.range' 1180 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1200 : (List.range' 1200 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1220 : (List.range' 1220 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1240 : (List.range' 1240 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder2 (a : Nat) (lo : 840≤a) (hi : a<1260) : numericOrderCheck a=true := by
  by_cases s1040 : a<1040
  ·
    by_cases s940 : a<940
    ·
      by_cases s880 : a<880
      ·
        by_cases s860 : a<860
        ·
          exact List.all_eq_true.mp reliefangleorder840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s900 : a<900
        ·
          exact List.all_eq_true.mp reliefangleorder880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s920 : a<920
          ·
            exact List.all_eq_true.mp reliefangleorder900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s980 : a<980
      ·
        by_cases s960 : a<960
        ·
          exact List.all_eq_true.mp reliefangleorder940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1000 : a<1000
        ·
          exact List.all_eq_true.mp reliefangleorder980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1020 : a<1020
          ·
            exact List.all_eq_true.mp reliefangleorder1000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder1020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1140 : a<1140
    ·
      by_cases s1080 : a<1080
      ·
        by_cases s1060 : a<1060
        ·
          exact List.all_eq_true.mp reliefangleorder1040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder1060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1100 : a<1100
        ·
          exact List.all_eq_true.mp reliefangleorder1080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1120 : a<1120
          ·
            exact List.all_eq_true.mp reliefangleorder1100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder1120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1200 : a<1200
      ·
        by_cases s1160 : a<1160
        ·
          exact List.all_eq_true.mp reliefangleorder1140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1180 : a<1180
          ·
            exact List.all_eq_true.mp reliefangleorder1160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder1180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1220 : a<1220
        ·
          exact List.all_eq_true.mp reliefangleorder1200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1240 : a<1240
          ·
            exact List.all_eq_true.mp reliefangleorder1220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder1240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
