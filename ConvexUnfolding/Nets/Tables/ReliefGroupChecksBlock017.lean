module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4352 : (List.range' 4352 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4368 : (List.range' 4368 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4384 : (List.range' 4384 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4400 : (List.range' 4400 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4416 : (List.range' 4416 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4432 : (List.range' 4432 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4448 : (List.range' 4448 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4464 : (List.range' 4464 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4480 : (List.range' 4480 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4496 : (List.range' 4496 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4512 : (List.range' 4512 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4528 : (List.range' 4528 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4544 : (List.range' 4544 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4560 : (List.range' 4560 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4576 : (List.range' 4576 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4592 : (List.range' 4592 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks17 (a : Nat) (lo : 4352≤a) (hi : a<4608) : groupCheck a=true := by
  by_cases s4480 : a<4480
  ·
    by_cases s4416 : a<4416
    ·
      by_cases s4384 : a<4384
      ·
        by_cases s4368 : a<4368
        ·
          exact List.all_eq_true.mp reliefgroupchecks4352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4400 : a<4400
        ·
          exact List.all_eq_true.mp reliefgroupchecks4384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4448 : a<4448
      ·
        by_cases s4432 : a<4432
        ·
          exact List.all_eq_true.mp reliefgroupchecks4416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4464 : a<4464
        ·
          exact List.all_eq_true.mp reliefgroupchecks4448 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4464 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4544 : a<4544
    ·
      by_cases s4512 : a<4512
      ·
        by_cases s4496 : a<4496
        ·
          exact List.all_eq_true.mp reliefgroupchecks4480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4496 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4528 : a<4528
        ·
          exact List.all_eq_true.mp reliefgroupchecks4512 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4576 : a<4576
      ·
        by_cases s4560 : a<4560
        ·
          exact List.all_eq_true.mp reliefgroupchecks4544 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4592 : a<4592
        ·
          exact List.all_eq_true.mp reliefgroupchecks4576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
