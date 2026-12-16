module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding23250 : (List.range' 23250 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23274 : (List.range' 23274 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23298 : (List.range' 23298 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23322 : (List.range' 23322 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23346 : (List.range' 23346 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23370 : (List.range' 23370 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23394 : (List.range' 23394 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23418 : (List.range' 23418 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23442 : (List.range' 23442 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23466 : (List.range' 23466 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23490 : (List.range' 23490 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23514 : (List.range' 23514 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23538 : (List.range' 23538 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23562 : (List.range' 23562 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23586 : (List.range' 23586 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23610 : (List.range' 23610 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23634 : (List.range' 23634 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23658 : (List.range' 23658 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23682 : (List.range' 23682 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23706 : (List.range' 23706 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23730 : (List.range' 23730 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23754 : (List.range' 23754 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23778 : (List.range' 23778 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23802 : (List.range' 23802 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23826 : (List.range' 23826 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23850 : (List.range' 23850 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23874 : (List.range' 23874 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23898 : (List.range' 23898 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23922 : (List.range' 23922 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23946 : (List.range' 23946 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23970 : (List.range' 23970 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23994 : (List.range' 23994 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding31 (a : Nat) (lo : 23250≤a) (hi : a<24000) : quickTagTest a=true := by
  by_cases s23634 : a<23634
  ·
    by_cases s23442 : a<23442
    ·
      by_cases s23346 : a<23346
      ·
        by_cases s23298 : a<23298
        ·
          by_cases s23274 : a<23274
          ·
            exact List.all_eq_true.mp relieftagbinding23250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23322 : a<23322
          ·
            exact List.all_eq_true.mp relieftagbinding23298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23394 : a<23394
        ·
          by_cases s23370 : a<23370
          ·
            exact List.all_eq_true.mp relieftagbinding23346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23418 : a<23418
          ·
            exact List.all_eq_true.mp relieftagbinding23394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23538 : a<23538
      ·
        by_cases s23490 : a<23490
        ·
          by_cases s23466 : a<23466
          ·
            exact List.all_eq_true.mp relieftagbinding23442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23514 : a<23514
          ·
            exact List.all_eq_true.mp relieftagbinding23490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23586 : a<23586
        ·
          by_cases s23562 : a<23562
          ·
            exact List.all_eq_true.mp relieftagbinding23538 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23562 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23610 : a<23610
          ·
            exact List.all_eq_true.mp relieftagbinding23586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s23826 : a<23826
    ·
      by_cases s23730 : a<23730
      ·
        by_cases s23682 : a<23682
        ·
          by_cases s23658 : a<23658
          ·
            exact List.all_eq_true.mp relieftagbinding23634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23706 : a<23706
          ·
            exact List.all_eq_true.mp relieftagbinding23682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23778 : a<23778
        ·
          by_cases s23754 : a<23754
          ·
            exact List.all_eq_true.mp relieftagbinding23730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23754 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23802 : a<23802
          ·
            exact List.all_eq_true.mp relieftagbinding23778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23922 : a<23922
      ·
        by_cases s23874 : a<23874
        ·
          by_cases s23850 : a<23850
          ·
            exact List.all_eq_true.mp relieftagbinding23826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23898 : a<23898
          ·
            exact List.all_eq_true.mp relieftagbinding23874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23898 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23970 : a<23970
        ·
          by_cases s23946 : a<23946
          ·
            exact List.all_eq_true.mp relieftagbinding23922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23994 : a<23994
          ·
            exact List.all_eq_true.mp relieftagbinding23970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
