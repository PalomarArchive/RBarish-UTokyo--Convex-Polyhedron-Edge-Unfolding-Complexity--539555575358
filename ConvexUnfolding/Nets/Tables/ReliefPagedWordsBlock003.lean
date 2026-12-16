module
public import ConvexUnfolding.Nets.Tables.ReliefLookupFlatCheck
public import ConvexUnfolding.Nets.Tables.ReliefContactPagedData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefpagedwords960 : (List.range' 960 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords976 : (List.range' 976 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords992 : (List.range' 992 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1008 : (List.range' 1008 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1024 : (List.range' 1024 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1040 : (List.range' 1040 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1056 : (List.range' 1056 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1072 : (List.range' 1072 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1088 : (List.range' 1088 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1104 : (List.range' 1104 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1120 : (List.range' 1120 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1136 : (List.range' 1136 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1152 : (List.range' 1152 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords1168 : (List.range' 1168 12).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
theorem checkRegionReliefPagedWords3 (a : Nat) (lo : 960≤a) (hi : a<1180) : geometryWordCheck a=true := by
  by_cases s1072 : a<1072
  ·
    by_cases s1008 : a<1008
    ·
      by_cases s976 : a<976
      ·
        exact List.all_eq_true.mp reliefpagedwords960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s992 : a<992
        ·
          exact List.all_eq_true.mp reliefpagedwords976 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1040 : a<1040
      ·
        by_cases s1024 : a<1024
        ·
          exact List.all_eq_true.mp reliefpagedwords1008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords1024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1056 : a<1056
        ·
          exact List.all_eq_true.mp reliefpagedwords1040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords1056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1120 : a<1120
    ·
      by_cases s1088 : a<1088
      ·
        exact List.all_eq_true.mp reliefpagedwords1072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1104 : a<1104
        ·
          exact List.all_eq_true.mp reliefpagedwords1088 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords1104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1152 : a<1152
      ·
        by_cases s1136 : a<1136
        ·
          exact List.all_eq_true.mp reliefpagedwords1120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords1136 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1168 : a<1168
        ·
          exact List.all_eq_true.mp reliefpagedwords1152 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords1168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
