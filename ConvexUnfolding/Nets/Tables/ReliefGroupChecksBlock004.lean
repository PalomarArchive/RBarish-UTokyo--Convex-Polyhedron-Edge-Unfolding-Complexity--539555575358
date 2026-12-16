module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1024 : (List.range' 1024 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1040 : (List.range' 1040 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1056 : (List.range' 1056 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1072 : (List.range' 1072 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1088 : (List.range' 1088 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1104 : (List.range' 1104 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1120 : (List.range' 1120 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1136 : (List.range' 1136 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1152 : (List.range' 1152 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1168 : (List.range' 1168 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1184 : (List.range' 1184 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1200 : (List.range' 1200 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1216 : (List.range' 1216 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1232 : (List.range' 1232 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1248 : (List.range' 1248 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks1264 : (List.range' 1264 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks4 (a : Nat) (lo : 1024≤a) (hi : a<1280) : groupCheck a=true := by
  by_cases s1152 : a<1152
  ·
    by_cases s1088 : a<1088
    ·
      by_cases s1056 : a<1056
      ·
        by_cases s1040 : a<1040
        ·
          exact List.all_eq_true.mp reliefgroupchecks1024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks1040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1072 : a<1072
        ·
          exact List.all_eq_true.mp reliefgroupchecks1056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks1072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1120 : a<1120
      ·
        by_cases s1104 : a<1104
        ·
          exact List.all_eq_true.mp reliefgroupchecks1088 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks1104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1136 : a<1136
        ·
          exact List.all_eq_true.mp reliefgroupchecks1120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks1136 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1216 : a<1216
    ·
      by_cases s1184 : a<1184
      ·
        by_cases s1168 : a<1168
        ·
          exact List.all_eq_true.mp reliefgroupchecks1152 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks1168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1200 : a<1200
        ·
          exact List.all_eq_true.mp reliefgroupchecks1184 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks1200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1248 : a<1248
      ·
        by_cases s1232 : a<1232
        ·
          exact List.all_eq_true.mp reliefgroupchecks1216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks1232 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1264 : a<1264
        ·
          exact List.all_eq_true.mp reliefgroupchecks1248 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks1264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
