module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6656 : (List.range' 6656 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6672 : (List.range' 6672 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6688 : (List.range' 6688 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6704 : (List.range' 6704 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6720 : (List.range' 6720 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6736 : (List.range' 6736 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6752 : (List.range' 6752 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6768 : (List.range' 6768 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6784 : (List.range' 6784 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6800 : (List.range' 6800 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6816 : (List.range' 6816 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6832 : (List.range' 6832 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6848 : (List.range' 6848 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6864 : (List.range' 6864 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6880 : (List.range' 6880 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6896 : (List.range' 6896 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks26 (a : Nat) (lo : 6656≤a) (hi : a<6912) : groupCheck a=true := by
  by_cases s6784 : a<6784
  ·
    by_cases s6720 : a<6720
    ·
      by_cases s6688 : a<6688
      ·
        by_cases s6672 : a<6672
        ·
          exact List.all_eq_true.mp reliefgroupchecks6656 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6704 : a<6704
        ·
          exact List.all_eq_true.mp reliefgroupchecks6688 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6752 : a<6752
      ·
        by_cases s6736 : a<6736
        ·
          exact List.all_eq_true.mp reliefgroupchecks6720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6736 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6768 : a<6768
        ·
          exact List.all_eq_true.mp reliefgroupchecks6752 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6848 : a<6848
    ·
      by_cases s6816 : a<6816
      ·
        by_cases s6800 : a<6800
        ·
          exact List.all_eq_true.mp reliefgroupchecks6784 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6832 : a<6832
        ·
          exact List.all_eq_true.mp reliefgroupchecks6816 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6832 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6880 : a<6880
      ·
        by_cases s6864 : a<6864
        ·
          exact List.all_eq_true.mp reliefgroupchecks6848 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6864 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6896 : a<6896
        ·
          exact List.all_eq_true.mp reliefgroupchecks6880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6896 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
