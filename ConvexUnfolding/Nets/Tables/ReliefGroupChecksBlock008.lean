module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2048 : (List.range' 2048 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2064 : (List.range' 2064 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2080 : (List.range' 2080 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2096 : (List.range' 2096 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2112 : (List.range' 2112 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2128 : (List.range' 2128 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2144 : (List.range' 2144 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2160 : (List.range' 2160 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2176 : (List.range' 2176 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2192 : (List.range' 2192 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2208 : (List.range' 2208 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2224 : (List.range' 2224 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2240 : (List.range' 2240 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2256 : (List.range' 2256 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2272 : (List.range' 2272 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks2288 : (List.range' 2288 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks8 (a : Nat) (lo : 2048≤a) (hi : a<2304) : groupCheck a=true := by
  by_cases s2176 : a<2176
  ·
    by_cases s2112 : a<2112
    ·
      by_cases s2080 : a<2080
      ·
        by_cases s2064 : a<2064
        ·
          exact List.all_eq_true.mp reliefgroupchecks2048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2064 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2096 : a<2096
        ·
          exact List.all_eq_true.mp reliefgroupchecks2080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2144 : a<2144
      ·
        by_cases s2128 : a<2128
        ·
          exact List.all_eq_true.mp reliefgroupchecks2112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2160 : a<2160
        ·
          exact List.all_eq_true.mp reliefgroupchecks2144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2240 : a<2240
    ·
      by_cases s2208 : a<2208
      ·
        by_cases s2192 : a<2192
        ·
          exact List.all_eq_true.mp reliefgroupchecks2176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2224 : a<2224
        ·
          exact List.all_eq_true.mp reliefgroupchecks2208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2272 : a<2272
      ·
        by_cases s2256 : a<2256
        ·
          exact List.all_eq_true.mp reliefgroupchecks2240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2288 : a<2288
        ·
          exact List.all_eq_true.mp reliefgroupchecks2272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks2288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
