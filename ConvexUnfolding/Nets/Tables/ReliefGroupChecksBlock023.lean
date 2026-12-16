module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5888 : (List.range' 5888 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5904 : (List.range' 5904 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5920 : (List.range' 5920 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5936 : (List.range' 5936 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5952 : (List.range' 5952 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5968 : (List.range' 5968 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5984 : (List.range' 5984 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6000 : (List.range' 6000 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6016 : (List.range' 6016 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6032 : (List.range' 6032 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6048 : (List.range' 6048 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6064 : (List.range' 6064 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6080 : (List.range' 6080 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6096 : (List.range' 6096 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6112 : (List.range' 6112 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6128 : (List.range' 6128 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks23 (a : Nat) (lo : 5888≤a) (hi : a<6144) : groupCheck a=true := by
  by_cases s6016 : a<6016
  ·
    by_cases s5952 : a<5952
    ·
      by_cases s5920 : a<5920
      ·
        by_cases s5904 : a<5904
        ·
          exact List.all_eq_true.mp reliefgroupchecks5888 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5904 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5936 : a<5936
        ·
          exact List.all_eq_true.mp reliefgroupchecks5920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5936 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5984 : a<5984
      ·
        by_cases s5968 : a<5968
        ·
          exact List.all_eq_true.mp reliefgroupchecks5952 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6000 : a<6000
        ·
          exact List.all_eq_true.mp reliefgroupchecks5984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6080 : a<6080
    ·
      by_cases s6048 : a<6048
      ·
        by_cases s6032 : a<6032
        ·
          exact List.all_eq_true.mp reliefgroupchecks6016 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6032 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6064 : a<6064
        ·
          exact List.all_eq_true.mp reliefgroupchecks6048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6064 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6112 : a<6112
      ·
        by_cases s6096 : a<6096
        ·
          exact List.all_eq_true.mp reliefgroupchecks6080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6128 : a<6128
        ·
          exact List.all_eq_true.mp reliefgroupchecks6112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
