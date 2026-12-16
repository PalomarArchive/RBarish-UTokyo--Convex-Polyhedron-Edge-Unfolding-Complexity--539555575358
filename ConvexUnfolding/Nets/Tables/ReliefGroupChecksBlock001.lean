module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks256 : (List.range' 256 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks272 : (List.range' 272 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks288 : (List.range' 288 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks304 : (List.range' 304 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks320 : (List.range' 320 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks336 : (List.range' 336 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks352 : (List.range' 352 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks368 : (List.range' 368 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks384 : (List.range' 384 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks400 : (List.range' 400 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks416 : (List.range' 416 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks432 : (List.range' 432 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks448 : (List.range' 448 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks464 : (List.range' 464 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks480 : (List.range' 480 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks496 : (List.range' 496 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks1 (a : Nat) (lo : 256≤a) (hi : a<512) : groupCheck a=true := by
  by_cases s384 : a<384
  ·
    by_cases s320 : a<320
    ·
      by_cases s288 : a<288
      ·
        by_cases s272 : a<272
        ·
          exact List.all_eq_true.mp reliefgroupchecks256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s304 : a<304
        ·
          exact List.all_eq_true.mp reliefgroupchecks288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks304 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s352 : a<352
      ·
        by_cases s336 : a<336
        ·
          exact List.all_eq_true.mp reliefgroupchecks320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s368 : a<368
        ·
          exact List.all_eq_true.mp reliefgroupchecks352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s448 : a<448
    ·
      by_cases s416 : a<416
      ·
        by_cases s400 : a<400
        ·
          exact List.all_eq_true.mp reliefgroupchecks384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s432 : a<432
        ·
          exact List.all_eq_true.mp reliefgroupchecks416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s480 : a<480
      ·
        by_cases s464 : a<464
        ·
          exact List.all_eq_true.mp reliefgroupchecks448 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks464 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s496 : a<496
        ·
          exact List.all_eq_true.mp reliefgroupchecks480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks496 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
