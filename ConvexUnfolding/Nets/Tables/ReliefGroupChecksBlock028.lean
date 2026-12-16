module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7168 : (List.range' 7168 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7184 : (List.range' 7184 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7200 : (List.range' 7200 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7216 : (List.range' 7216 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7232 : (List.range' 7232 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7248 : (List.range' 7248 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7264 : (List.range' 7264 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7280 : (List.range' 7280 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7296 : (List.range' 7296 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7312 : (List.range' 7312 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7328 : (List.range' 7328 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7344 : (List.range' 7344 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7360 : (List.range' 7360 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7376 : (List.range' 7376 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7392 : (List.range' 7392 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7408 : (List.range' 7408 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks28 (a : Nat) (lo : 7168≤a) (hi : a<7424) : groupCheck a=true := by
  by_cases s7296 : a<7296
  ·
    by_cases s7232 : a<7232
    ·
      by_cases s7200 : a<7200
      ·
        by_cases s7184 : a<7184
        ·
          exact List.all_eq_true.mp reliefgroupchecks7168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7184 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7216 : a<7216
        ·
          exact List.all_eq_true.mp reliefgroupchecks7200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7264 : a<7264
      ·
        by_cases s7248 : a<7248
        ·
          exact List.all_eq_true.mp reliefgroupchecks7232 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7248 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7280 : a<7280
        ·
          exact List.all_eq_true.mp reliefgroupchecks7264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7360 : a<7360
    ·
      by_cases s7328 : a<7328
      ·
        by_cases s7312 : a<7312
        ·
          exact List.all_eq_true.mp reliefgroupchecks7296 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7344 : a<7344
        ·
          exact List.all_eq_true.mp reliefgroupchecks7328 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7392 : a<7392
      ·
        by_cases s7376 : a<7376
        ·
          exact List.all_eq_true.mp reliefgroupchecks7360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7408 : a<7408
        ·
          exact List.all_eq_true.mp reliefgroupchecks7392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
