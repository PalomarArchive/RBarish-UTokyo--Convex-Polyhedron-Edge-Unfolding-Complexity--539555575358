module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6400 : (List.range' 6400 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6416 : (List.range' 6416 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6432 : (List.range' 6432 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6448 : (List.range' 6448 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6464 : (List.range' 6464 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6480 : (List.range' 6480 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6496 : (List.range' 6496 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6512 : (List.range' 6512 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6528 : (List.range' 6528 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6544 : (List.range' 6544 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6560 : (List.range' 6560 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6576 : (List.range' 6576 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6592 : (List.range' 6592 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6608 : (List.range' 6608 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6624 : (List.range' 6624 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6640 : (List.range' 6640 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks25 (a : Nat) (lo : 6400≤a) (hi : a<6656) : groupCheck a=true := by
  by_cases s6528 : a<6528
  ·
    by_cases s6464 : a<6464
    ·
      by_cases s6432 : a<6432
      ·
        by_cases s6416 : a<6416
        ·
          exact List.all_eq_true.mp reliefgroupchecks6400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6448 : a<6448
        ·
          exact List.all_eq_true.mp reliefgroupchecks6432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6448 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6496 : a<6496
      ·
        by_cases s6480 : a<6480
        ·
          exact List.all_eq_true.mp reliefgroupchecks6464 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6512 : a<6512
        ·
          exact List.all_eq_true.mp reliefgroupchecks6496 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6512 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6592 : a<6592
    ·
      by_cases s6560 : a<6560
      ·
        by_cases s6544 : a<6544
        ·
          exact List.all_eq_true.mp reliefgroupchecks6528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6544 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6576 : a<6576
        ·
          exact List.all_eq_true.mp reliefgroupchecks6560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6624 : a<6624
      ·
        by_cases s6608 : a<6608
        ·
          exact List.all_eq_true.mp reliefgroupchecks6592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6640 : a<6640
        ·
          exact List.all_eq_true.mp reliefgroupchecks6624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
