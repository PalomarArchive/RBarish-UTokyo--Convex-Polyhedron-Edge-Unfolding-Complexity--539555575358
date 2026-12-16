module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge2700 : (List.range' 2700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2720 : (List.range' 2720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2740 : (List.range' 2740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2760 : (List.range' 2760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2780 : (List.range' 2780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2800 : (List.range' 2800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2820 : (List.range' 2820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2840 : (List.range' 2840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2860 : (List.range' 2860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2880 : (List.range' 2880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2900 : (List.range' 2900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2920 : (List.range' 2920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2940 : (List.range' 2940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2960 : (List.range' 2960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2980 : (List.range' 2980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3000 : (List.range' 3000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3020 : (List.range' 3020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3040 : (List.range' 3040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3060 : (List.range' 3060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3080 : (List.range' 3080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3100 : (List.range' 3100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3120 : (List.range' 3120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3140 : (List.range' 3140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3160 : (List.range' 3160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3180 : (List.range' 3180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3200 : (List.range' 3200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3220 : (List.range' 3220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge5 (a : Nat) (lo : 2700≤a) (hi : a<3240) : numericAngleCheck a=true := by
  by_cases s2960 : a<2960
  ·
    by_cases s2820 : a<2820
    ·
      by_cases s2760 : a<2760
      ·
        by_cases s2720 : a<2720
        ·
          exact List.all_eq_true.mp reliefangleedge2700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2740 : a<2740
          ·
            exact List.all_eq_true.mp reliefangleedge2720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2780 : a<2780
        ·
          exact List.all_eq_true.mp reliefangleedge2760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2800 : a<2800
          ·
            exact List.all_eq_true.mp reliefangleedge2780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2880 : a<2880
      ·
        by_cases s2840 : a<2840
        ·
          exact List.all_eq_true.mp reliefangleedge2820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2860 : a<2860
          ·
            exact List.all_eq_true.mp reliefangleedge2840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2920 : a<2920
        ·
          by_cases s2900 : a<2900
          ·
            exact List.all_eq_true.mp reliefangleedge2880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2940 : a<2940
          ·
            exact List.all_eq_true.mp reliefangleedge2920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3100 : a<3100
    ·
      by_cases s3020 : a<3020
      ·
        by_cases s2980 : a<2980
        ·
          exact List.all_eq_true.mp reliefangleedge2960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3000 : a<3000
          ·
            exact List.all_eq_true.mp reliefangleedge2980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3060 : a<3060
        ·
          by_cases s3040 : a<3040
          ·
            exact List.all_eq_true.mp reliefangleedge3020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3080 : a<3080
          ·
            exact List.all_eq_true.mp reliefangleedge3060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3160 : a<3160
      ·
        by_cases s3120 : a<3120
        ·
          exact List.all_eq_true.mp reliefangleedge3100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3140 : a<3140
          ·
            exact List.all_eq_true.mp reliefangleedge3120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3200 : a<3200
        ·
          by_cases s3180 : a<3180
          ·
            exact List.all_eq_true.mp reliefangleedge3160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3220 : a<3220
          ·
            exact List.all_eq_true.mp reliefangleedge3200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
