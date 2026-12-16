module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5376 : (List.range' 5376 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5392 : (List.range' 5392 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5408 : (List.range' 5408 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5424 : (List.range' 5424 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5440 : (List.range' 5440 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5456 : (List.range' 5456 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5472 : (List.range' 5472 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5488 : (List.range' 5488 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5504 : (List.range' 5504 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5520 : (List.range' 5520 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5536 : (List.range' 5536 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5552 : (List.range' 5552 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5568 : (List.range' 5568 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5584 : (List.range' 5584 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5600 : (List.range' 5600 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5616 : (List.range' 5616 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks21 (a : Nat) (lo : 5376≤a) (hi : a<5632) : groupCheck a=true := by
  by_cases s5504 : a<5504
  ·
    by_cases s5440 : a<5440
    ·
      by_cases s5408 : a<5408
      ·
        by_cases s5392 : a<5392
        ·
          exact List.all_eq_true.mp reliefgroupchecks5376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5424 : a<5424
        ·
          exact List.all_eq_true.mp reliefgroupchecks5408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5424 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5472 : a<5472
      ·
        by_cases s5456 : a<5456
        ·
          exact List.all_eq_true.mp reliefgroupchecks5440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5488 : a<5488
        ·
          exact List.all_eq_true.mp reliefgroupchecks5472 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5488 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5568 : a<5568
    ·
      by_cases s5536 : a<5536
      ·
        by_cases s5520 : a<5520
        ·
          exact List.all_eq_true.mp reliefgroupchecks5504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5552 : a<5552
        ·
          exact List.all_eq_true.mp reliefgroupchecks5536 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5600 : a<5600
      ·
        by_cases s5584 : a<5584
        ·
          exact List.all_eq_true.mp reliefgroupchecks5568 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5584 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5616 : a<5616
        ·
          exact List.all_eq_true.mp reliefgroupchecks5600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5616 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
