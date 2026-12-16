module
public import ConvexUnfolding.Nets.Tables.ReliefLookupFlatCheck
public import ConvexUnfolding.Nets.Tables.ReliefContactPagedData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefpagedwords320 : (List.range' 320 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords336 : (List.range' 336 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords352 : (List.range' 352 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords368 : (List.range' 368 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords384 : (List.range' 384 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords400 : (List.range' 400 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords416 : (List.range' 416 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords432 : (List.range' 432 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords448 : (List.range' 448 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords464 : (List.range' 464 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords480 : (List.range' 480 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords496 : (List.range' 496 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords512 : (List.range' 512 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords528 : (List.range' 528 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords544 : (List.range' 544 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords560 : (List.range' 560 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords576 : (List.range' 576 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords592 : (List.range' 592 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords608 : (List.range' 608 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords624 : (List.range' 624 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
theorem checkRegionReliefPagedWords1 (a : Nat) (lo : 320≤a) (hi : a<640) : geometryWordCheck a=true := by
  by_cases s480 : a<480
  ·
    by_cases s400 : a<400
    ·
      by_cases s352 : a<352
      ·
        by_cases s336 : a<336
        ·
          exact List.all_eq_true.mp reliefpagedwords320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s368 : a<368
        ·
          exact List.all_eq_true.mp reliefpagedwords352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s384 : a<384
          ·
            exact List.all_eq_true.mp reliefpagedwords368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s432 : a<432
      ·
        by_cases s416 : a<416
        ·
          exact List.all_eq_true.mp reliefpagedwords400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s448 : a<448
        ·
          exact List.all_eq_true.mp reliefpagedwords432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s464 : a<464
          ·
            exact List.all_eq_true.mp reliefpagedwords448 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords464 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s560 : a<560
    ·
      by_cases s512 : a<512
      ·
        by_cases s496 : a<496
        ·
          exact List.all_eq_true.mp reliefpagedwords480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords496 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s528 : a<528
        ·
          exact List.all_eq_true.mp reliefpagedwords512 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s544 : a<544
          ·
            exact List.all_eq_true.mp reliefpagedwords528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords544 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s592 : a<592
      ·
        by_cases s576 : a<576
        ·
          exact List.all_eq_true.mp reliefpagedwords560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s608 : a<608
        ·
          exact List.all_eq_true.mp reliefpagedwords592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s624 : a<624
          ·
            exact List.all_eq_true.mp reliefpagedwords608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
