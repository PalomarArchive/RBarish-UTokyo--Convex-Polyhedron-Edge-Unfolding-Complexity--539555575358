module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding11250 : (List.range' 11250 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11274 : (List.range' 11274 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11298 : (List.range' 11298 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11322 : (List.range' 11322 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11346 : (List.range' 11346 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11370 : (List.range' 11370 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11394 : (List.range' 11394 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11418 : (List.range' 11418 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11442 : (List.range' 11442 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11466 : (List.range' 11466 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11490 : (List.range' 11490 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11514 : (List.range' 11514 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11538 : (List.range' 11538 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11562 : (List.range' 11562 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11586 : (List.range' 11586 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11610 : (List.range' 11610 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11634 : (List.range' 11634 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11658 : (List.range' 11658 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11682 : (List.range' 11682 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11706 : (List.range' 11706 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11730 : (List.range' 11730 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11754 : (List.range' 11754 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11778 : (List.range' 11778 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11802 : (List.range' 11802 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11826 : (List.range' 11826 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11850 : (List.range' 11850 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11874 : (List.range' 11874 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11898 : (List.range' 11898 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11922 : (List.range' 11922 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11946 : (List.range' 11946 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11970 : (List.range' 11970 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11994 : (List.range' 11994 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding15 (a : Nat) (lo : 11250≤a) (hi : a<12000) : quickTagTest a=true := by
  by_cases s11634 : a<11634
  ·
    by_cases s11442 : a<11442
    ·
      by_cases s11346 : a<11346
      ·
        by_cases s11298 : a<11298
        ·
          by_cases s11274 : a<11274
          ·
            exact List.all_eq_true.mp relieftagbinding11250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11322 : a<11322
          ·
            exact List.all_eq_true.mp relieftagbinding11298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11394 : a<11394
        ·
          by_cases s11370 : a<11370
          ·
            exact List.all_eq_true.mp relieftagbinding11346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11418 : a<11418
          ·
            exact List.all_eq_true.mp relieftagbinding11394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s11538 : a<11538
      ·
        by_cases s11490 : a<11490
        ·
          by_cases s11466 : a<11466
          ·
            exact List.all_eq_true.mp relieftagbinding11442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11514 : a<11514
          ·
            exact List.all_eq_true.mp relieftagbinding11490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11586 : a<11586
        ·
          by_cases s11562 : a<11562
          ·
            exact List.all_eq_true.mp relieftagbinding11538 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11562 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11610 : a<11610
          ·
            exact List.all_eq_true.mp relieftagbinding11586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s11826 : a<11826
    ·
      by_cases s11730 : a<11730
      ·
        by_cases s11682 : a<11682
        ·
          by_cases s11658 : a<11658
          ·
            exact List.all_eq_true.mp relieftagbinding11634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11706 : a<11706
          ·
            exact List.all_eq_true.mp relieftagbinding11682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11778 : a<11778
        ·
          by_cases s11754 : a<11754
          ·
            exact List.all_eq_true.mp relieftagbinding11730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11754 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11802 : a<11802
          ·
            exact List.all_eq_true.mp relieftagbinding11778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s11922 : a<11922
      ·
        by_cases s11874 : a<11874
        ·
          by_cases s11850 : a<11850
          ·
            exact List.all_eq_true.mp relieftagbinding11826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11898 : a<11898
          ·
            exact List.all_eq_true.mp relieftagbinding11874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11898 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11970 : a<11970
        ·
          by_cases s11946 : a<11946
          ·
            exact List.all_eq_true.mp relieftagbinding11922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11994 : a<11994
          ·
            exact List.all_eq_true.mp relieftagbinding11970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
