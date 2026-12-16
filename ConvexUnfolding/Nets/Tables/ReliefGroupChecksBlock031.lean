module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7936 : (List.range' 7936 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7952 : (List.range' 7952 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7968 : (List.range' 7968 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks7984 : (List.range' 7984 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8000 : (List.range' 8000 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8016 : (List.range' 8016 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8032 : (List.range' 8032 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8048 : (List.range' 8048 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8064 : (List.range' 8064 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8080 : (List.range' 8080 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8096 : (List.range' 8096 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8112 : (List.range' 8112 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8128 : (List.range' 8128 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8144 : (List.range' 8144 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8160 : (List.range' 8160 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8176 : (List.range' 8176 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks31 (a : Nat) (lo : 7936≤a) (hi : a<8192) : groupCheck a=true := by
  by_cases s8064 : a<8064
  ·
    by_cases s8000 : a<8000
    ·
      by_cases s7968 : a<7968
      ·
        by_cases s7952 : a<7952
        ·
          exact List.all_eq_true.mp reliefgroupchecks7936 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7952 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7984 : a<7984
        ·
          exact List.all_eq_true.mp reliefgroupchecks7968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks7984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8032 : a<8032
      ·
        by_cases s8016 : a<8016
        ·
          exact List.all_eq_true.mp reliefgroupchecks8000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks8016 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8048 : a<8048
        ·
          exact List.all_eq_true.mp reliefgroupchecks8032 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks8048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8128 : a<8128
    ·
      by_cases s8096 : a<8096
      ·
        by_cases s8080 : a<8080
        ·
          exact List.all_eq_true.mp reliefgroupchecks8064 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks8080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8112 : a<8112
        ·
          exact List.all_eq_true.mp reliefgroupchecks8096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks8112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8160 : a<8160
      ·
        by_cases s8144 : a<8144
        ·
          exact List.all_eq_true.mp reliefgroupchecks8128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks8144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8176 : a<8176
        ·
          exact List.all_eq_true.mp reliefgroupchecks8160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks8176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
