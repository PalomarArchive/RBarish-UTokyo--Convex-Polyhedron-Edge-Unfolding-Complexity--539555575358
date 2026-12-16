module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieffacedelta3360 : (List.range' 3360 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3380 : (List.range' 3380 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3400 : (List.range' 3400 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3420 : (List.range' 3420 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3440 : (List.range' 3440 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3460 : (List.range' 3460 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3480 : (List.range' 3480 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3500 : (List.range' 3500 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3520 : (List.range' 3520 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3540 : (List.range' 3540 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3560 : (List.range' 3560 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3580 : (List.range' 3580 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3600 : (List.range' 3600 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3620 : (List.range' 3620 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3640 : (List.range' 3640 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3660 : (List.range' 3660 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3680 : (List.range' 3680 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3700 : (List.range' 3700 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3720 : (List.range' 3720 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3740 : (List.range' 3740 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3760 : (List.range' 3760 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
theorem checkRegionReliefFaceDelta8 (a : Nat) (lo : 3360≤a) (hi : a<3780) : deltaCheck a=true := by
  by_cases s3560 : a<3560
  ·
    by_cases s3460 : a<3460
    ·
      by_cases s3400 : a<3400
      ·
        by_cases s3380 : a<3380
        ·
          exact List.all_eq_true.mp relieffacedelta3360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta3380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3420 : a<3420
        ·
          exact List.all_eq_true.mp relieffacedelta3400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3440 : a<3440
          ·
            exact List.all_eq_true.mp relieffacedelta3420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3500 : a<3500
      ·
        by_cases s3480 : a<3480
        ·
          exact List.all_eq_true.mp relieffacedelta3460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta3480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3520 : a<3520
        ·
          exact List.all_eq_true.mp relieffacedelta3500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3540 : a<3540
          ·
            exact List.all_eq_true.mp relieffacedelta3520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3660 : a<3660
    ·
      by_cases s3600 : a<3600
      ·
        by_cases s3580 : a<3580
        ·
          exact List.all_eq_true.mp relieffacedelta3560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta3580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3620 : a<3620
        ·
          exact List.all_eq_true.mp relieffacedelta3600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3640 : a<3640
          ·
            exact List.all_eq_true.mp relieffacedelta3620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3720 : a<3720
      ·
        by_cases s3680 : a<3680
        ·
          exact List.all_eq_true.mp relieffacedelta3660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3700 : a<3700
          ·
            exact List.all_eq_true.mp relieffacedelta3680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3740 : a<3740
        ·
          exact List.all_eq_true.mp relieffacedelta3720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3760 : a<3760
          ·
            exact List.all_eq_true.mp relieffacedelta3740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
