module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8192 : (List.range' 8192 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8208 : (List.range' 8208 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8224 : (List.range' 8224 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8240 : (List.range' 8240 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8256 : (List.range' 8256 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8272 : (List.range' 8272 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8288 : (List.range' 8288 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks8304 : (List.range' 8304 2).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks32 (a : Nat) (lo : 8192≤a) (hi : a<8306) : groupCheck a=true := by
  by_cases s8256 : a<8256
  ·
    by_cases s8224 : a<8224
    ·
      by_cases s8208 : a<8208
      ·
        exact List.all_eq_true.mp reliefgroupchecks8192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefgroupchecks8208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8240 : a<8240
      ·
        exact List.all_eq_true.mp reliefgroupchecks8224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefgroupchecks8240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8288 : a<8288
    ·
      by_cases s8272 : a<8272
      ·
        exact List.all_eq_true.mp reliefgroupchecks8256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefgroupchecks8272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8304 : a<8304
      ·
        exact List.all_eq_true.mp reliefgroupchecks8288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefgroupchecks8304 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
