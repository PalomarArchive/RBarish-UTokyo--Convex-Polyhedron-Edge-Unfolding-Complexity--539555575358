module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4096 : (List.range' 4096 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4112 : (List.range' 4112 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4128 : (List.range' 4128 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4144 : (List.range' 4144 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4160 : (List.range' 4160 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4176 : (List.range' 4176 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4192 : (List.range' 4192 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4208 : (List.range' 4208 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4224 : (List.range' 4224 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4240 : (List.range' 4240 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4256 : (List.range' 4256 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4272 : (List.range' 4272 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4288 : (List.range' 4288 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4304 : (List.range' 4304 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4320 : (List.range' 4320 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4336 : (List.range' 4336 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks16 (a : Nat) (lo : 4096≤a) (hi : a<4352) : groupCheck a=true := by
  by_cases s4224 : a<4224
  ·
    by_cases s4160 : a<4160
    ·
      by_cases s4128 : a<4128
      ·
        by_cases s4112 : a<4112
        ·
          exact List.all_eq_true.mp reliefgroupchecks4096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4144 : a<4144
        ·
          exact List.all_eq_true.mp reliefgroupchecks4128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4192 : a<4192
      ·
        by_cases s4176 : a<4176
        ·
          exact List.all_eq_true.mp reliefgroupchecks4160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4208 : a<4208
        ·
          exact List.all_eq_true.mp reliefgroupchecks4192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4288 : a<4288
    ·
      by_cases s4256 : a<4256
      ·
        by_cases s4240 : a<4240
        ·
          exact List.all_eq_true.mp reliefgroupchecks4224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4272 : a<4272
        ·
          exact List.all_eq_true.mp reliefgroupchecks4256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4320 : a<4320
      ·
        by_cases s4304 : a<4304
        ·
          exact List.all_eq_true.mp reliefgroupchecks4288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4304 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4336 : a<4336
        ·
          exact List.all_eq_true.mp reliefgroupchecks4320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
