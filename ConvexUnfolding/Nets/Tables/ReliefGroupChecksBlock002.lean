module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks512 : (List.range' 512 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks528 : (List.range' 528 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks544 : (List.range' 544 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks560 : (List.range' 560 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks576 : (List.range' 576 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks592 : (List.range' 592 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks608 : (List.range' 608 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks624 : (List.range' 624 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks640 : (List.range' 640 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks656 : (List.range' 656 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks672 : (List.range' 672 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks688 : (List.range' 688 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks704 : (List.range' 704 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks720 : (List.range' 720 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks736 : (List.range' 736 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks752 : (List.range' 752 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks2 (a : Nat) (lo : 512≤a) (hi : a<768) : groupCheck a=true := by
  by_cases s640 : a<640
  ·
    by_cases s576 : a<576
    ·
      by_cases s544 : a<544
      ·
        by_cases s528 : a<528
        ·
          exact List.all_eq_true.mp reliefgroupchecks512 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s560 : a<560
        ·
          exact List.all_eq_true.mp reliefgroupchecks544 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s608 : a<608
      ·
        by_cases s592 : a<592
        ·
          exact List.all_eq_true.mp reliefgroupchecks576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s624 : a<624
        ·
          exact List.all_eq_true.mp reliefgroupchecks608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s704 : a<704
    ·
      by_cases s672 : a<672
      ·
        by_cases s656 : a<656
        ·
          exact List.all_eq_true.mp reliefgroupchecks640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks656 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s688 : a<688
        ·
          exact List.all_eq_true.mp reliefgroupchecks672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks688 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s736 : a<736
      ·
        by_cases s720 : a<720
        ·
          exact List.all_eq_true.mp reliefgroupchecks704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s752 : a<752
        ·
          exact List.all_eq_true.mp reliefgroupchecks736 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks752 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
