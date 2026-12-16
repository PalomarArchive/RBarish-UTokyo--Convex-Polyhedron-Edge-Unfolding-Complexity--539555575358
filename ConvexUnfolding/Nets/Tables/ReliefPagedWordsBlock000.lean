module
public import ConvexUnfolding.Nets.Tables.ReliefLookupFlatCheck
public import ConvexUnfolding.Nets.Tables.ReliefContactPagedData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefpagedwords0 : (List.range' 0 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords16 : (List.range' 16 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords32 : (List.range' 32 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords48 : (List.range' 48 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords64 : (List.range' 64 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords80 : (List.range' 80 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords96 : (List.range' 96 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords112 : (List.range' 112 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords128 : (List.range' 128 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords144 : (List.range' 144 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords160 : (List.range' 160 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords176 : (List.range' 176 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords192 : (List.range' 192 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords208 : (List.range' 208 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords224 : (List.range' 224 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords240 : (List.range' 240 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords256 : (List.range' 256 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords272 : (List.range' 272 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords288 : (List.range' 288 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords304 : (List.range' 304 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
theorem checkRegionReliefPagedWords0 (a : Nat) (lo : 0≤a) (hi : a<320) : geometryWordCheck a=true := by
  by_cases s160 : a<160
  ·
    by_cases s80 : a<80
    ·
      by_cases s32 : a<32
      ·
        by_cases s16 : a<16
        ·
          exact List.all_eq_true.mp reliefpagedwords0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords16 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s48 : a<48
        ·
          exact List.all_eq_true.mp reliefpagedwords32 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s64 : a<64
          ·
            exact List.all_eq_true.mp reliefpagedwords48 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords64 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s112 : a<112
      ·
        by_cases s96 : a<96
        ·
          exact List.all_eq_true.mp reliefpagedwords80 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords96 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s128 : a<128
        ·
          exact List.all_eq_true.mp reliefpagedwords112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s144 : a<144
          ·
            exact List.all_eq_true.mp reliefpagedwords128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s240 : a<240
    ·
      by_cases s192 : a<192
      ·
        by_cases s176 : a<176
        ·
          exact List.all_eq_true.mp reliefpagedwords160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s208 : a<208
        ·
          exact List.all_eq_true.mp reliefpagedwords192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s224 : a<224
          ·
            exact List.all_eq_true.mp reliefpagedwords208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s272 : a<272
      ·
        by_cases s256 : a<256
        ·
          exact List.all_eq_true.mp reliefpagedwords240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s288 : a<288
        ·
          exact List.all_eq_true.mp reliefpagedwords272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s304 : a<304
          ·
            exact List.all_eq_true.mp reliefpagedwords288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords304 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
