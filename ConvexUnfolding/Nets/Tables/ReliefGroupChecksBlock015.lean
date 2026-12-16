module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3840 : (List.range' 3840 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3856 : (List.range' 3856 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3872 : (List.range' 3872 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3888 : (List.range' 3888 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3904 : (List.range' 3904 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3920 : (List.range' 3920 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3936 : (List.range' 3936 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3952 : (List.range' 3952 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3968 : (List.range' 3968 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3984 : (List.range' 3984 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4000 : (List.range' 4000 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4016 : (List.range' 4016 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4032 : (List.range' 4032 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4048 : (List.range' 4048 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4064 : (List.range' 4064 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4080 : (List.range' 4080 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks15 (a : Nat) (lo : 3840≤a) (hi : a<4096) : groupCheck a=true := by
  by_cases s3968 : a<3968
  ·
    by_cases s3904 : a<3904
    ·
      by_cases s3872 : a<3872
      ·
        by_cases s3856 : a<3856
        ·
          exact List.all_eq_true.mp reliefgroupchecks3840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3856 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3888 : a<3888
        ·
          exact List.all_eq_true.mp reliefgroupchecks3872 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3888 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3936 : a<3936
      ·
        by_cases s3920 : a<3920
        ·
          exact List.all_eq_true.mp reliefgroupchecks3904 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3952 : a<3952
        ·
          exact List.all_eq_true.mp reliefgroupchecks3936 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3952 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4032 : a<4032
    ·
      by_cases s4000 : a<4000
      ·
        by_cases s3984 : a<3984
        ·
          exact List.all_eq_true.mp reliefgroupchecks3968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4016 : a<4016
        ·
          exact List.all_eq_true.mp reliefgroupchecks4000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4016 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4064 : a<4064
      ·
        by_cases s4048 : a<4048
        ·
          exact List.all_eq_true.mp reliefgroupchecks4032 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4080 : a<4080
        ·
          exact List.all_eq_true.mp reliefgroupchecks4064 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
