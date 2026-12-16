module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks0 : (List.range' 0 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks16 : (List.range' 16 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks32 : (List.range' 32 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks48 : (List.range' 48 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks64 : (List.range' 64 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks80 : (List.range' 80 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks96 : (List.range' 96 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks112 : (List.range' 112 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks128 : (List.range' 128 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks144 : (List.range' 144 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks160 : (List.range' 160 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks176 : (List.range' 176 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks192 : (List.range' 192 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks208 : (List.range' 208 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks224 : (List.range' 224 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks240 : (List.range' 240 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks0 (a : Nat) (lo : 0≤a) (hi : a<256) : groupCheck a=true := by
  by_cases s128 : a<128
  ·
    by_cases s64 : a<64
    ·
      by_cases s32 : a<32
      ·
        by_cases s16 : a<16
        ·
          exact List.all_eq_true.mp reliefgroupchecks0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks16 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s48 : a<48
        ·
          exact List.all_eq_true.mp reliefgroupchecks32 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks48 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s96 : a<96
      ·
        by_cases s80 : a<80
        ·
          exact List.all_eq_true.mp reliefgroupchecks64 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks80 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s112 : a<112
        ·
          exact List.all_eq_true.mp reliefgroupchecks96 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s192 : a<192
    ·
      by_cases s160 : a<160
      ·
        by_cases s144 : a<144
        ·
          exact List.all_eq_true.mp reliefgroupchecks128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s176 : a<176
        ·
          exact List.all_eq_true.mp reliefgroupchecks160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s224 : a<224
      ·
        by_cases s208 : a<208
        ·
          exact List.all_eq_true.mp reliefgroupchecks192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s240 : a<240
        ·
          exact List.all_eq_true.mp reliefgroupchecks224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
