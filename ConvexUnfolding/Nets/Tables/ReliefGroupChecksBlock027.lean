module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6912 : (List.range' 6912 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6928 : (List.range' 6928 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6944 : (List.range' 6944 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6960 : (List.range' 6960 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6976 : (List.range' 6976 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6992 : (List.range' 6992 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7008 : (List.range' 7008 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7024 : (List.range' 7024 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7040 : (List.range' 7040 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7056 : (List.range' 7056 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7072 : (List.range' 7072 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7088 : (List.range' 7088 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7104 : (List.range' 7104 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7120 : (List.range' 7120 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7136 : (List.range' 7136 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7152 : (List.range' 7152 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks27 (a : Nat) (lo : 6912≤a) (hi : a<7168) : groupCheck a=true := by
  by_cases s7040 : a<7040
  ·
    by_cases s6976 : a<6976
    ·
      by_cases s6944 : a<6944
      ·
        by_cases s6928 : a<6928
        ·
          exact List.all_eq_true.mp reliefgroupchecks6912 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6928 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6960 : a<6960
        ·
          exact List.all_eq_true.mp reliefgroupchecks6944 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7008 : a<7008
      ·
        by_cases s6992 : a<6992
        ·
          exact List.all_eq_true.mp reliefgroupchecks6976 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7024 : a<7024
        ·
          exact List.all_eq_true.mp reliefgroupchecks7008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7104 : a<7104
    ·
      by_cases s7072 : a<7072
      ·
        by_cases s7056 : a<7056
        ·
          exact List.all_eq_true.mp reliefgroupchecks7040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7088 : a<7088
        ·
          exact List.all_eq_true.mp reliefgroupchecks7072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7088 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7136 : a<7136
      ·
        by_cases s7120 : a<7120
        ·
          exact List.all_eq_true.mp reliefgroupchecks7104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7152 : a<7152
        ·
          exact List.all_eq_true.mp reliefgroupchecks7136 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7152 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
