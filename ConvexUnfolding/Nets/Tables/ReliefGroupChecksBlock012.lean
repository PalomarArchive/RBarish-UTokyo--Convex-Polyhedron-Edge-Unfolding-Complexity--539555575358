module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3072 : (List.range' 3072 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3088 : (List.range' 3088 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3104 : (List.range' 3104 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3120 : (List.range' 3120 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3136 : (List.range' 3136 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3152 : (List.range' 3152 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3168 : (List.range' 3168 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3184 : (List.range' 3184 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3200 : (List.range' 3200 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3216 : (List.range' 3216 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3232 : (List.range' 3232 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3248 : (List.range' 3248 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3264 : (List.range' 3264 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3280 : (List.range' 3280 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3296 : (List.range' 3296 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks3312 : (List.range' 3312 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks12 (a : Nat) (lo : 3072≤a) (hi : a<3328) : groupCheck a=true := by
  by_cases s3200 : a<3200
  ·
    by_cases s3136 : a<3136
    ·
      by_cases s3104 : a<3104
      ·
        by_cases s3088 : a<3088
        ·
          exact List.all_eq_true.mp reliefgroupchecks3072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3088 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3120 : a<3120
        ·
          exact List.all_eq_true.mp reliefgroupchecks3104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3168 : a<3168
      ·
        by_cases s3152 : a<3152
        ·
          exact List.all_eq_true.mp reliefgroupchecks3136 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3152 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3184 : a<3184
        ·
          exact List.all_eq_true.mp reliefgroupchecks3168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3184 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3264 : a<3264
    ·
      by_cases s3232 : a<3232
      ·
        by_cases s3216 : a<3216
        ·
          exact List.all_eq_true.mp reliefgroupchecks3200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3248 : a<3248
        ·
          exact List.all_eq_true.mp reliefgroupchecks3232 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3248 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3296 : a<3296
      ·
        by_cases s3280 : a<3280
        ·
          exact List.all_eq_true.mp reliefgroupchecks3264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3312 : a<3312
        ·
          exact List.all_eq_true.mp reliefgroupchecks3296 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks3312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
