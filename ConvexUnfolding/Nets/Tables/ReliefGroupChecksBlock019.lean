module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4864 : (List.range' 4864 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4880 : (List.range' 4880 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4896 : (List.range' 4896 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4912 : (List.range' 4912 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4928 : (List.range' 4928 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4944 : (List.range' 4944 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4960 : (List.range' 4960 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4976 : (List.range' 4976 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks4992 : (List.range' 4992 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5008 : (List.range' 5008 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5024 : (List.range' 5024 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5040 : (List.range' 5040 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5056 : (List.range' 5056 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5072 : (List.range' 5072 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5088 : (List.range' 5088 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefgroupchecks5104 : (List.range' 5104 16).all groupCheck=true := by rw [← Lookup.groupCheckF_eq]; decide +kernel
theorem checkRegionReliefGroupChecks19 (a : Nat) (lo : 4864≤a) (hi : a<5120) : groupCheck a=true := by
  by_cases s4992 : a<4992
  ·
    by_cases s4928 : a<4928
    ·
      by_cases s4896 : a<4896
      ·
        by_cases s4880 : a<4880
        ·
          exact List.all_eq_true.mp reliefgroupchecks4864 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4912 : a<4912
        ·
          exact List.all_eq_true.mp reliefgroupchecks4896 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4912 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4960 : a<4960
      ·
        by_cases s4944 : a<4944
        ·
          exact List.all_eq_true.mp reliefgroupchecks4928 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4944 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4976 : a<4976
        ·
          exact List.all_eq_true.mp reliefgroupchecks4960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks4976 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5056 : a<5056
    ·
      by_cases s5024 : a<5024
      ·
        by_cases s5008 : a<5008
        ·
          exact List.all_eq_true.mp reliefgroupchecks4992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5040 : a<5040
        ·
          exact List.all_eq_true.mp reliefgroupchecks5024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5088 : a<5088
      ·
        by_cases s5072 : a<5072
        ·
          exact List.all_eq_true.mp reliefgroupchecks5056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5104 : a<5104
        ·
          exact List.all_eq_true.mp reliefgroupchecks5088 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefgroupchecks5104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
