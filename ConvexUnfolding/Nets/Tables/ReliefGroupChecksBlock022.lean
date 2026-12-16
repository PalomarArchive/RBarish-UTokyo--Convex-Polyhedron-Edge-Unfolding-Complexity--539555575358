module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5632 : (List.range' 5632 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5648 : (List.range' 5648 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5664 : (List.range' 5664 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5680 : (List.range' 5680 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5696 : (List.range' 5696 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5712 : (List.range' 5712 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5728 : (List.range' 5728 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5744 : (List.range' 5744 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5760 : (List.range' 5760 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5776 : (List.range' 5776 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5792 : (List.range' 5792 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5808 : (List.range' 5808 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5824 : (List.range' 5824 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5840 : (List.range' 5840 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5856 : (List.range' 5856 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5872 : (List.range' 5872 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks22 (a : Nat) (lo : 5632≤a) (hi : a<5888) : groupCheck a=true := by
  by_cases s5760 : a<5760
  ·
    by_cases s5696 : a<5696
    ·
      by_cases s5664 : a<5664
      ·
        by_cases s5648 : a<5648
        ·
          exact List.all_eq_true.mp reliefgroupchecks5632 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5680 : a<5680
        ·
          exact List.all_eq_true.mp reliefgroupchecks5664 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5728 : a<5728
      ·
        by_cases s5712 : a<5712
        ·
          exact List.all_eq_true.mp reliefgroupchecks5696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5744 : a<5744
        ·
          exact List.all_eq_true.mp reliefgroupchecks5728 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5824 : a<5824
    ·
      by_cases s5792 : a<5792
      ·
        by_cases s5776 : a<5776
        ·
          exact List.all_eq_true.mp reliefgroupchecks5760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5776 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5808 : a<5808
        ·
          exact List.all_eq_true.mp reliefgroupchecks5792 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5808 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5856 : a<5856
      ·
        by_cases s5840 : a<5840
        ·
          exact List.all_eq_true.mp reliefgroupchecks5824 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5872 : a<5872
        ·
          exact List.all_eq_true.mp reliefgroupchecks5856 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5872 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
