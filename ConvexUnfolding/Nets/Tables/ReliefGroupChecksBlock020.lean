module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5120 : (List.range' 5120 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5136 : (List.range' 5136 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5152 : (List.range' 5152 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5168 : (List.range' 5168 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5184 : (List.range' 5184 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5200 : (List.range' 5200 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5216 : (List.range' 5216 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5232 : (List.range' 5232 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5248 : (List.range' 5248 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5264 : (List.range' 5264 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5280 : (List.range' 5280 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5296 : (List.range' 5296 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5312 : (List.range' 5312 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5328 : (List.range' 5328 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5344 : (List.range' 5344 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5360 : (List.range' 5360 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks20 (a : Nat) (lo : 5120≤a) (hi : a<5376) : groupCheck a=true := by
  by_cases s5248 : a<5248
  ·
    by_cases s5184 : a<5184
    ·
      by_cases s5152 : a<5152
      ·
        by_cases s5136 : a<5136
        ·
          exact List.all_eq_true.mp reliefgroupchecks5120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5136 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5168 : a<5168
        ·
          exact List.all_eq_true.mp reliefgroupchecks5152 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5216 : a<5216
      ·
        by_cases s5200 : a<5200
        ·
          exact List.all_eq_true.mp reliefgroupchecks5184 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5232 : a<5232
        ·
          exact List.all_eq_true.mp reliefgroupchecks5216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5232 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5312 : a<5312
    ·
      by_cases s5280 : a<5280
      ·
        by_cases s5264 : a<5264
        ·
          exact List.all_eq_true.mp reliefgroupchecks5248 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5296 : a<5296
        ·
          exact List.all_eq_true.mp reliefgroupchecks5280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5296 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5344 : a<5344
      ·
        by_cases s5328 : a<5328
        ·
          exact List.all_eq_true.mp reliefgroupchecks5312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5328 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5360 : a<5360
        ·
          exact List.all_eq_true.mp reliefgroupchecks5344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
