module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7424 : (List.range' 7424 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7440 : (List.range' 7440 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7456 : (List.range' 7456 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7472 : (List.range' 7472 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7488 : (List.range' 7488 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7504 : (List.range' 7504 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7520 : (List.range' 7520 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7536 : (List.range' 7536 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7552 : (List.range' 7552 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7568 : (List.range' 7568 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7584 : (List.range' 7584 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7600 : (List.range' 7600 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7616 : (List.range' 7616 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7632 : (List.range' 7632 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7648 : (List.range' 7648 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7664 : (List.range' 7664 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks29 (a : Nat) (lo : 7424≤a) (hi : a<7680) : groupCheck a=true := by
  by_cases s7552 : a<7552
  ·
    by_cases s7488 : a<7488
    ·
      by_cases s7456 : a<7456
      ·
        by_cases s7440 : a<7440
        ·
          exact List.all_eq_true.mp reliefgroupchecks7424 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7472 : a<7472
        ·
          exact List.all_eq_true.mp reliefgroupchecks7456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7472 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7520 : a<7520
      ·
        by_cases s7504 : a<7504
        ·
          exact List.all_eq_true.mp reliefgroupchecks7488 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7536 : a<7536
        ·
          exact List.all_eq_true.mp reliefgroupchecks7520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7536 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7616 : a<7616
    ·
      by_cases s7584 : a<7584
      ·
        by_cases s7568 : a<7568
        ·
          exact List.all_eq_true.mp reliefgroupchecks7552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7568 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7600 : a<7600
        ·
          exact List.all_eq_true.mp reliefgroupchecks7584 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7648 : a<7648
      ·
        by_cases s7632 : a<7632
        ·
          exact List.all_eq_true.mp reliefgroupchecks7616 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7632 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7664 : a<7664
        ·
          exact List.all_eq_true.mp reliefgroupchecks7648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7664 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
