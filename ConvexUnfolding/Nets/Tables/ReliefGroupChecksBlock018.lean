module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4608 : (List.range' 4608 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4624 : (List.range' 4624 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4640 : (List.range' 4640 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4656 : (List.range' 4656 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4672 : (List.range' 4672 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4688 : (List.range' 4688 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4704 : (List.range' 4704 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4720 : (List.range' 4720 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4736 : (List.range' 4736 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4752 : (List.range' 4752 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4768 : (List.range' 4768 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4784 : (List.range' 4784 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4800 : (List.range' 4800 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4816 : (List.range' 4816 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4832 : (List.range' 4832 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4848 : (List.range' 4848 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks18 (a : Nat) (lo : 4608≤a) (hi : a<4864) : groupCheck a=true := by
  by_cases s4736 : a<4736
  ·
    by_cases s4672 : a<4672
    ·
      by_cases s4640 : a<4640
      ·
        by_cases s4624 : a<4624
        ·
          exact List.all_eq_true.mp reliefgroupchecks4608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4656 : a<4656
        ·
          exact List.all_eq_true.mp reliefgroupchecks4640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4656 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4704 : a<4704
      ·
        by_cases s4688 : a<4688
        ·
          exact List.all_eq_true.mp reliefgroupchecks4672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4688 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4720 : a<4720
        ·
          exact List.all_eq_true.mp reliefgroupchecks4704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4800 : a<4800
    ·
      by_cases s4768 : a<4768
      ·
        by_cases s4752 : a<4752
        ·
          exact List.all_eq_true.mp reliefgroupchecks4736 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4752 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4784 : a<4784
        ·
          exact List.all_eq_true.mp reliefgroupchecks4768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4784 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4832 : a<4832
      ·
        by_cases s4816 : a<4816
        ·
          exact List.all_eq_true.mp reliefgroupchecks4800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4816 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4848 : a<4848
        ·
          exact List.all_eq_true.mp reliefgroupchecks4832 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4848 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
