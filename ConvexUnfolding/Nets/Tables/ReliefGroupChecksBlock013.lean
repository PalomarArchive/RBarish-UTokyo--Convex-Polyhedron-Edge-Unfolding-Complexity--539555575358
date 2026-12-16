module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3328 : (List.range' 3328 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3344 : (List.range' 3344 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3360 : (List.range' 3360 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3376 : (List.range' 3376 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3392 : (List.range' 3392 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3408 : (List.range' 3408 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3424 : (List.range' 3424 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3440 : (List.range' 3440 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3456 : (List.range' 3456 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3472 : (List.range' 3472 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3488 : (List.range' 3488 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3504 : (List.range' 3504 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3520 : (List.range' 3520 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3536 : (List.range' 3536 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3552 : (List.range' 3552 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3568 : (List.range' 3568 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks13 (a : Nat) (lo : 3328≤a) (hi : a<3584) : groupCheck a=true := by
  by_cases s3456 : a<3456
  ·
    by_cases s3392 : a<3392
    ·
      by_cases s3360 : a<3360
      ·
        by_cases s3344 : a<3344
        ·
          exact List.all_eq_true.mp reliefgroupchecks3328 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3376 : a<3376
        ·
          exact List.all_eq_true.mp reliefgroupchecks3360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3424 : a<3424
      ·
        by_cases s3408 : a<3408
        ·
          exact List.all_eq_true.mp reliefgroupchecks3392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3440 : a<3440
        ·
          exact List.all_eq_true.mp reliefgroupchecks3424 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3520 : a<3520
    ·
      by_cases s3488 : a<3488
      ·
        by_cases s3472 : a<3472
        ·
          exact List.all_eq_true.mp reliefgroupchecks3456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3472 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3504 : a<3504
        ·
          exact List.all_eq_true.mp reliefgroupchecks3488 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3552 : a<3552
      ·
        by_cases s3536 : a<3536
        ·
          exact List.all_eq_true.mp reliefgroupchecks3520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3536 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3568 : a<3568
        ·
          exact List.all_eq_true.mp reliefgroupchecks3552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3568 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
