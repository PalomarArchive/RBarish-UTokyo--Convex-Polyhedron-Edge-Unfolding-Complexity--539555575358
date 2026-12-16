module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks768 : (List.range' 768 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks784 : (List.range' 784 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks800 : (List.range' 800 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks816 : (List.range' 816 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks832 : (List.range' 832 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks848 : (List.range' 848 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks864 : (List.range' 864 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks880 : (List.range' 880 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks896 : (List.range' 896 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks912 : (List.range' 912 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks928 : (List.range' 928 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks944 : (List.range' 944 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks960 : (List.range' 960 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks976 : (List.range' 976 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks992 : (List.range' 992 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1008 : (List.range' 1008 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks3 (a : Nat) (lo : 768≤a) (hi : a<1024) : groupCheck a=true := by
  by_cases s896 : a<896
  ·
    by_cases s832 : a<832
    ·
      by_cases s800 : a<800
      ·
        by_cases s784 : a<784
        ·
          exact List.all_eq_true.mp reliefgroupchecks768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks784 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s816 : a<816
        ·
          exact List.all_eq_true.mp reliefgroupchecks800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks816 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s864 : a<864
      ·
        by_cases s848 : a<848
        ·
          exact List.all_eq_true.mp reliefgroupchecks832 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks848 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s880 : a<880
        ·
          exact List.all_eq_true.mp reliefgroupchecks864 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s960 : a<960
    ·
      by_cases s928 : a<928
      ·
        by_cases s912 : a<912
        ·
          exact List.all_eq_true.mp reliefgroupchecks896 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks912 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s944 : a<944
        ·
          exact List.all_eq_true.mp reliefgroupchecks928 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks944 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s992 : a<992
      ·
        by_cases s976 : a<976
        ·
          exact List.all_eq_true.mp reliefgroupchecks960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks976 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1008 : a<1008
        ·
          exact List.all_eq_true.mp reliefgroupchecks992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks1008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
