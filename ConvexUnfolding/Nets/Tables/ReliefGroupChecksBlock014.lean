module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3584 : (List.range' 3584 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3600 : (List.range' 3600 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3616 : (List.range' 3616 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3632 : (List.range' 3632 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3648 : (List.range' 3648 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3664 : (List.range' 3664 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3680 : (List.range' 3680 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3696 : (List.range' 3696 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3712 : (List.range' 3712 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3728 : (List.range' 3728 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3744 : (List.range' 3744 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3760 : (List.range' 3760 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3776 : (List.range' 3776 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3792 : (List.range' 3792 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3808 : (List.range' 3808 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3824 : (List.range' 3824 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks14 (a : Nat) (lo : 3584≤a) (hi : a<3840) : groupCheck a=true := by
  by_cases s3712 : a<3712
  ·
    by_cases s3648 : a<3648
    ·
      by_cases s3616 : a<3616
      ·
        by_cases s3600 : a<3600
        ·
          exact List.all_eq_true.mp reliefgroupchecks3584 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3632 : a<3632
        ·
          exact List.all_eq_true.mp reliefgroupchecks3616 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3632 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3680 : a<3680
      ·
        by_cases s3664 : a<3664
        ·
          exact List.all_eq_true.mp reliefgroupchecks3648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3664 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3696 : a<3696
        ·
          exact List.all_eq_true.mp reliefgroupchecks3680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3776 : a<3776
    ·
      by_cases s3744 : a<3744
      ·
        by_cases s3728 : a<3728
        ·
          exact List.all_eq_true.mp reliefgroupchecks3712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3728 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3760 : a<3760
        ·
          exact List.all_eq_true.mp reliefgroupchecks3744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3808 : a<3808
      ·
        by_cases s3792 : a<3792
        ·
          exact List.all_eq_true.mp reliefgroupchecks3776 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3792 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3824 : a<3824
        ·
          exact List.all_eq_true.mp reliefgroupchecks3808 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3824 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
