module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding26250 : (List.range' 26250 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26274 : (List.range' 26274 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26298 : (List.range' 26298 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26322 : (List.range' 26322 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26346 : (List.range' 26346 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26370 : (List.range' 26370 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26394 : (List.range' 26394 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26418 : (List.range' 26418 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26442 : (List.range' 26442 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26466 : (List.range' 26466 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26490 : (List.range' 26490 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26514 : (List.range' 26514 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26538 : (List.range' 26538 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26562 : (List.range' 26562 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26586 : (List.range' 26586 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26610 : (List.range' 26610 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26634 : (List.range' 26634 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26658 : (List.range' 26658 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26682 : (List.range' 26682 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26706 : (List.range' 26706 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26730 : (List.range' 26730 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26754 : (List.range' 26754 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26778 : (List.range' 26778 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26802 : (List.range' 26802 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26826 : (List.range' 26826 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26850 : (List.range' 26850 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26874 : (List.range' 26874 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26898 : (List.range' 26898 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26922 : (List.range' 26922 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26946 : (List.range' 26946 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26970 : (List.range' 26970 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26994 : (List.range' 26994 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding35 (a : Nat) (lo : 26250≤a) (hi : a<27000) : quickTagTest a=true := by
  by_cases s26634 : a<26634
  ·
    by_cases s26442 : a<26442
    ·
      by_cases s26346 : a<26346
      ·
        by_cases s26298 : a<26298
        ·
          by_cases s26274 : a<26274
          ·
            exact List.all_eq_true.mp relieftagbinding26250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26322 : a<26322
          ·
            exact List.all_eq_true.mp relieftagbinding26298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26394 : a<26394
        ·
          by_cases s26370 : a<26370
          ·
            exact List.all_eq_true.mp relieftagbinding26346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26418 : a<26418
          ·
            exact List.all_eq_true.mp relieftagbinding26394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26538 : a<26538
      ·
        by_cases s26490 : a<26490
        ·
          by_cases s26466 : a<26466
          ·
            exact List.all_eq_true.mp relieftagbinding26442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26514 : a<26514
          ·
            exact List.all_eq_true.mp relieftagbinding26490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26586 : a<26586
        ·
          by_cases s26562 : a<26562
          ·
            exact List.all_eq_true.mp relieftagbinding26538 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26562 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26610 : a<26610
          ·
            exact List.all_eq_true.mp relieftagbinding26586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26826 : a<26826
    ·
      by_cases s26730 : a<26730
      ·
        by_cases s26682 : a<26682
        ·
          by_cases s26658 : a<26658
          ·
            exact List.all_eq_true.mp relieftagbinding26634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26706 : a<26706
          ·
            exact List.all_eq_true.mp relieftagbinding26682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26778 : a<26778
        ·
          by_cases s26754 : a<26754
          ·
            exact List.all_eq_true.mp relieftagbinding26730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26754 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26802 : a<26802
          ·
            exact List.all_eq_true.mp relieftagbinding26778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26922 : a<26922
      ·
        by_cases s26874 : a<26874
        ·
          by_cases s26850 : a<26850
          ·
            exact List.all_eq_true.mp relieftagbinding26826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26898 : a<26898
          ·
            exact List.all_eq_true.mp relieftagbinding26874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26898 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26970 : a<26970
        ·
          by_cases s26946 : a<26946
          ·
            exact List.all_eq_true.mp relieftagbinding26922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26994 : a<26994
          ·
            exact List.all_eq_true.mp relieftagbinding26970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
