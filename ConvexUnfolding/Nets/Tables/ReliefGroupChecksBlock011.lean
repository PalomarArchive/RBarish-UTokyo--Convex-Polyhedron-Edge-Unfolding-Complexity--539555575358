module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2816 : (List.range' 2816 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2832 : (List.range' 2832 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2848 : (List.range' 2848 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2864 : (List.range' 2864 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2880 : (List.range' 2880 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2896 : (List.range' 2896 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2912 : (List.range' 2912 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2928 : (List.range' 2928 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2944 : (List.range' 2944 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2960 : (List.range' 2960 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2976 : (List.range' 2976 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2992 : (List.range' 2992 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3008 : (List.range' 3008 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3024 : (List.range' 3024 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3040 : (List.range' 3040 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3056 : (List.range' 3056 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks11 (a : Nat) (lo : 2816≤a) (hi : a<3072) : groupCheck a=true := by
  by_cases s2944 : a<2944
  ·
    by_cases s2880 : a<2880
    ·
      by_cases s2848 : a<2848
      ·
        by_cases s2832 : a<2832
        ·
          exact List.all_eq_true.mp reliefgroupchecks2816 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2832 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2864 : a<2864
        ·
          exact List.all_eq_true.mp reliefgroupchecks2848 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2864 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2912 : a<2912
      ·
        by_cases s2896 : a<2896
        ·
          exact List.all_eq_true.mp reliefgroupchecks2880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2896 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2928 : a<2928
        ·
          exact List.all_eq_true.mp reliefgroupchecks2912 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2928 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3008 : a<3008
    ·
      by_cases s2976 : a<2976
      ·
        by_cases s2960 : a<2960
        ·
          exact List.all_eq_true.mp reliefgroupchecks2944 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2992 : a<2992
        ·
          exact List.all_eq_true.mp reliefgroupchecks2976 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3040 : a<3040
      ·
        by_cases s3024 : a<3024
        ·
          exact List.all_eq_true.mp reliefgroupchecks3008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3056 : a<3056
        ·
          exact List.all_eq_true.mp reliefgroupchecks3040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
