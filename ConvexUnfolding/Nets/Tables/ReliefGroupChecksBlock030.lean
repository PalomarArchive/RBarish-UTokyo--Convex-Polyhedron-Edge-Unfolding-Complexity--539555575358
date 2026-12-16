module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7680 : (List.range' 7680 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7696 : (List.range' 7696 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7712 : (List.range' 7712 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7728 : (List.range' 7728 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7744 : (List.range' 7744 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7760 : (List.range' 7760 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7776 : (List.range' 7776 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7792 : (List.range' 7792 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7808 : (List.range' 7808 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7824 : (List.range' 7824 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7840 : (List.range' 7840 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7856 : (List.range' 7856 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7872 : (List.range' 7872 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7888 : (List.range' 7888 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7904 : (List.range' 7904 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7920 : (List.range' 7920 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks30 (a : Nat) (lo : 7680≤a) (hi : a<7936) : groupCheck a=true := by
  by_cases s7808 : a<7808
  ·
    by_cases s7744 : a<7744
    ·
      by_cases s7712 : a<7712
      ·
        by_cases s7696 : a<7696
        ·
          exact List.all_eq_true.mp reliefgroupchecks7680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7728 : a<7728
        ·
          exact List.all_eq_true.mp reliefgroupchecks7712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7728 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7776 : a<7776
      ·
        by_cases s7760 : a<7760
        ·
          exact List.all_eq_true.mp reliefgroupchecks7744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7792 : a<7792
        ·
          exact List.all_eq_true.mp reliefgroupchecks7776 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7792 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7872 : a<7872
    ·
      by_cases s7840 : a<7840
      ·
        by_cases s7824 : a<7824
        ·
          exact List.all_eq_true.mp reliefgroupchecks7808 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7824 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7856 : a<7856
        ·
          exact List.all_eq_true.mp reliefgroupchecks7840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7856 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7904 : a<7904
      ·
        by_cases s7888 : a<7888
        ·
          exact List.all_eq_true.mp reliefgroupchecks7872 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7888 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7920 : a<7920
        ·
          exact List.all_eq_true.mp reliefgroupchecks7904 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
