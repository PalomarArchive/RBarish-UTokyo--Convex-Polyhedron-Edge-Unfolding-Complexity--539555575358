module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge3240 : (List.range' 3240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3260 : (List.range' 3260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3280 : (List.range' 3280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3300 : (List.range' 3300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3320 : (List.range' 3320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3340 : (List.range' 3340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3360 : (List.range' 3360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3380 : (List.range' 3380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3400 : (List.range' 3400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3420 : (List.range' 3420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3440 : (List.range' 3440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3460 : (List.range' 3460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3480 : (List.range' 3480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3500 : (List.range' 3500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3520 : (List.range' 3520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3540 : (List.range' 3540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3560 : (List.range' 3560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3580 : (List.range' 3580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3600 : (List.range' 3600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3620 : (List.range' 3620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3640 : (List.range' 3640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3660 : (List.range' 3660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3680 : (List.range' 3680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3700 : (List.range' 3700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3720 : (List.range' 3720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3740 : (List.range' 3740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3760 : (List.range' 3760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge6 (a : Nat) (lo : 3240≤a) (hi : a<3780) : numericAngleCheck a=true := by
  by_cases s3500 : a<3500
  ·
    by_cases s3360 : a<3360
    ·
      by_cases s3300 : a<3300
      ·
        by_cases s3260 : a<3260
        ·
          exact List.all_eq_true.mp reliefangleedge3240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3280 : a<3280
          ·
            exact List.all_eq_true.mp reliefangleedge3260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3320 : a<3320
        ·
          exact List.all_eq_true.mp reliefangleedge3300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3340 : a<3340
          ·
            exact List.all_eq_true.mp reliefangleedge3320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3420 : a<3420
      ·
        by_cases s3380 : a<3380
        ·
          exact List.all_eq_true.mp reliefangleedge3360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3400 : a<3400
          ·
            exact List.all_eq_true.mp reliefangleedge3380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3460 : a<3460
        ·
          by_cases s3440 : a<3440
          ·
            exact List.all_eq_true.mp reliefangleedge3420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3480 : a<3480
          ·
            exact List.all_eq_true.mp reliefangleedge3460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3640 : a<3640
    ·
      by_cases s3560 : a<3560
      ·
        by_cases s3520 : a<3520
        ·
          exact List.all_eq_true.mp reliefangleedge3500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3540 : a<3540
          ·
            exact List.all_eq_true.mp reliefangleedge3520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3600 : a<3600
        ·
          by_cases s3580 : a<3580
          ·
            exact List.all_eq_true.mp reliefangleedge3560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3620 : a<3620
          ·
            exact List.all_eq_true.mp reliefangleedge3600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3700 : a<3700
      ·
        by_cases s3660 : a<3660
        ·
          exact List.all_eq_true.mp reliefangleedge3640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3680 : a<3680
          ·
            exact List.all_eq_true.mp reliefangleedge3660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3740 : a<3740
        ·
          by_cases s3720 : a<3720
          ·
            exact List.all_eq_true.mp reliefangleedge3700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3760 : a<3760
          ·
            exact List.all_eq_true.mp reliefangleedge3740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
