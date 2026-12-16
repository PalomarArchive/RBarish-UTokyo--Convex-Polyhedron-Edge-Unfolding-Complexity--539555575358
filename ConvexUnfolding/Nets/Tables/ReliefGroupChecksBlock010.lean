module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2560 : (List.range' 2560 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2576 : (List.range' 2576 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2592 : (List.range' 2592 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2608 : (List.range' 2608 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2624 : (List.range' 2624 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2640 : (List.range' 2640 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2656 : (List.range' 2656 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2672 : (List.range' 2672 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2688 : (List.range' 2688 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2704 : (List.range' 2704 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2720 : (List.range' 2720 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2736 : (List.range' 2736 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2752 : (List.range' 2752 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2768 : (List.range' 2768 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2784 : (List.range' 2784 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2800 : (List.range' 2800 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks10 (a : Nat) (lo : 2560≤a) (hi : a<2816) : groupCheck a=true := by
  by_cases s2688 : a<2688
  ·
    by_cases s2624 : a<2624
    ·
      by_cases s2592 : a<2592
      ·
        by_cases s2576 : a<2576
        ·
          exact List.all_eq_true.mp reliefgroupchecks2560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2608 : a<2608
        ·
          exact List.all_eq_true.mp reliefgroupchecks2592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2656 : a<2656
      ·
        by_cases s2640 : a<2640
        ·
          exact List.all_eq_true.mp reliefgroupchecks2624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2672 : a<2672
        ·
          exact List.all_eq_true.mp reliefgroupchecks2656 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2752 : a<2752
    ·
      by_cases s2720 : a<2720
      ·
        by_cases s2704 : a<2704
        ·
          exact List.all_eq_true.mp reliefgroupchecks2688 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2736 : a<2736
        ·
          exact List.all_eq_true.mp reliefgroupchecks2720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2736 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2784 : a<2784
      ·
        by_cases s2768 : a<2768
        ·
          exact List.all_eq_true.mp reliefgroupchecks2752 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2800 : a<2800
        ·
          exact List.all_eq_true.mp reliefgroupchecks2784 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
