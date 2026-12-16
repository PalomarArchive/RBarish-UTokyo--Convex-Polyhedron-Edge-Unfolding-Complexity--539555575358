module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding2250 : (List.range' 2250 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2274 : (List.range' 2274 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2298 : (List.range' 2298 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2322 : (List.range' 2322 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2346 : (List.range' 2346 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2370 : (List.range' 2370 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2394 : (List.range' 2394 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2418 : (List.range' 2418 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2442 : (List.range' 2442 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2466 : (List.range' 2466 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2490 : (List.range' 2490 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2514 : (List.range' 2514 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2538 : (List.range' 2538 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2562 : (List.range' 2562 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2586 : (List.range' 2586 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2610 : (List.range' 2610 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2634 : (List.range' 2634 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2658 : (List.range' 2658 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2682 : (List.range' 2682 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2706 : (List.range' 2706 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2730 : (List.range' 2730 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2754 : (List.range' 2754 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2778 : (List.range' 2778 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2802 : (List.range' 2802 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2826 : (List.range' 2826 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2850 : (List.range' 2850 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2874 : (List.range' 2874 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2898 : (List.range' 2898 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2922 : (List.range' 2922 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2946 : (List.range' 2946 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2970 : (List.range' 2970 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2994 : (List.range' 2994 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding3 (a : Nat) (lo : 2250≤a) (hi : a<3000) : quickTagTest a=true := by
  by_cases s2634 : a<2634
  ·
    by_cases s2442 : a<2442
    ·
      by_cases s2346 : a<2346
      ·
        by_cases s2298 : a<2298
        ·
          by_cases s2274 : a<2274
          ·
            exact List.all_eq_true.mp relieftagbinding2250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2322 : a<2322
          ·
            exact List.all_eq_true.mp relieftagbinding2298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2394 : a<2394
        ·
          by_cases s2370 : a<2370
          ·
            exact List.all_eq_true.mp relieftagbinding2346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2418 : a<2418
          ·
            exact List.all_eq_true.mp relieftagbinding2394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2538 : a<2538
      ·
        by_cases s2490 : a<2490
        ·
          by_cases s2466 : a<2466
          ·
            exact List.all_eq_true.mp relieftagbinding2442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2514 : a<2514
          ·
            exact List.all_eq_true.mp relieftagbinding2490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2586 : a<2586
        ·
          by_cases s2562 : a<2562
          ·
            exact List.all_eq_true.mp relieftagbinding2538 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2562 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2610 : a<2610
          ·
            exact List.all_eq_true.mp relieftagbinding2586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2826 : a<2826
    ·
      by_cases s2730 : a<2730
      ·
        by_cases s2682 : a<2682
        ·
          by_cases s2658 : a<2658
          ·
            exact List.all_eq_true.mp relieftagbinding2634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2706 : a<2706
          ·
            exact List.all_eq_true.mp relieftagbinding2682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2778 : a<2778
        ·
          by_cases s2754 : a<2754
          ·
            exact List.all_eq_true.mp relieftagbinding2730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2754 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2802 : a<2802
          ·
            exact List.all_eq_true.mp relieftagbinding2778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2922 : a<2922
      ·
        by_cases s2874 : a<2874
        ·
          by_cases s2850 : a<2850
          ·
            exact List.all_eq_true.mp relieftagbinding2826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2898 : a<2898
          ·
            exact List.all_eq_true.mp relieftagbinding2874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2898 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2970 : a<2970
        ·
          by_cases s2946 : a<2946
          ·
            exact List.all_eq_true.mp relieftagbinding2922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2994 : a<2994
          ·
            exact List.all_eq_true.mp relieftagbinding2970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
