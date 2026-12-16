module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6144 : (List.range' 6144 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6160 : (List.range' 6160 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6176 : (List.range' 6176 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6192 : (List.range' 6192 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6208 : (List.range' 6208 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6224 : (List.range' 6224 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6240 : (List.range' 6240 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6256 : (List.range' 6256 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6272 : (List.range' 6272 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6288 : (List.range' 6288 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6304 : (List.range' 6304 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6320 : (List.range' 6320 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6336 : (List.range' 6336 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6352 : (List.range' 6352 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6368 : (List.range' 6368 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks6384 : (List.range' 6384 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks24 (a : Nat) (lo : 6144≤a) (hi : a<6400) : groupCheck a=true := by
  by_cases s6272 : a<6272
  ·
    by_cases s6208 : a<6208
    ·
      by_cases s6176 : a<6176
      ·
        by_cases s6160 : a<6160
        ·
          exact List.all_eq_true.mp reliefgroupchecks6144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6192 : a<6192
        ·
          exact List.all_eq_true.mp reliefgroupchecks6176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6240 : a<6240
      ·
        by_cases s6224 : a<6224
        ·
          exact List.all_eq_true.mp reliefgroupchecks6208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6256 : a<6256
        ·
          exact List.all_eq_true.mp reliefgroupchecks6240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6336 : a<6336
    ·
      by_cases s6304 : a<6304
      ·
        by_cases s6288 : a<6288
        ·
          exact List.all_eq_true.mp reliefgroupchecks6272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6320 : a<6320
        ·
          exact List.all_eq_true.mp reliefgroupchecks6304 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6368 : a<6368
      ·
        by_cases s6352 : a<6352
        ·
          exact List.all_eq_true.mp reliefgroupchecks6336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6384 : a<6384
        ·
          exact List.all_eq_true.mp reliefgroupchecks6368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks6384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
