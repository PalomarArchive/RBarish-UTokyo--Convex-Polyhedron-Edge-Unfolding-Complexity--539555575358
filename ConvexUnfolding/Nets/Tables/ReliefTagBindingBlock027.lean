module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding20250 : (List.range' 20250 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20274 : (List.range' 20274 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20298 : (List.range' 20298 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20322 : (List.range' 20322 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20346 : (List.range' 20346 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20370 : (List.range' 20370 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20394 : (List.range' 20394 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20418 : (List.range' 20418 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20442 : (List.range' 20442 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20466 : (List.range' 20466 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20490 : (List.range' 20490 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20514 : (List.range' 20514 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20538 : (List.range' 20538 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20562 : (List.range' 20562 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20586 : (List.range' 20586 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20610 : (List.range' 20610 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20634 : (List.range' 20634 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20658 : (List.range' 20658 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20682 : (List.range' 20682 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20706 : (List.range' 20706 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20730 : (List.range' 20730 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20754 : (List.range' 20754 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20778 : (List.range' 20778 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20802 : (List.range' 20802 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20826 : (List.range' 20826 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20850 : (List.range' 20850 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20874 : (List.range' 20874 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20898 : (List.range' 20898 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20922 : (List.range' 20922 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20946 : (List.range' 20946 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20970 : (List.range' 20970 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20994 : (List.range' 20994 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding27 (a : Nat) (lo : 20250≤a) (hi : a<21000) : quickTagTest a=true := by
  by_cases s20634 : a<20634
  ·
    by_cases s20442 : a<20442
    ·
      by_cases s20346 : a<20346
      ·
        by_cases s20298 : a<20298
        ·
          by_cases s20274 : a<20274
          ·
            exact List.all_eq_true.mp relieftagbinding20250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20322 : a<20322
          ·
            exact List.all_eq_true.mp relieftagbinding20298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20394 : a<20394
        ·
          by_cases s20370 : a<20370
          ·
            exact List.all_eq_true.mp relieftagbinding20346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20418 : a<20418
          ·
            exact List.all_eq_true.mp relieftagbinding20394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20538 : a<20538
      ·
        by_cases s20490 : a<20490
        ·
          by_cases s20466 : a<20466
          ·
            exact List.all_eq_true.mp relieftagbinding20442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20514 : a<20514
          ·
            exact List.all_eq_true.mp relieftagbinding20490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20586 : a<20586
        ·
          by_cases s20562 : a<20562
          ·
            exact List.all_eq_true.mp relieftagbinding20538 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20562 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20610 : a<20610
          ·
            exact List.all_eq_true.mp relieftagbinding20586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s20826 : a<20826
    ·
      by_cases s20730 : a<20730
      ·
        by_cases s20682 : a<20682
        ·
          by_cases s20658 : a<20658
          ·
            exact List.all_eq_true.mp relieftagbinding20634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20706 : a<20706
          ·
            exact List.all_eq_true.mp relieftagbinding20682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20778 : a<20778
        ·
          by_cases s20754 : a<20754
          ·
            exact List.all_eq_true.mp relieftagbinding20730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20754 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20802 : a<20802
          ·
            exact List.all_eq_true.mp relieftagbinding20778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20922 : a<20922
      ·
        by_cases s20874 : a<20874
        ·
          by_cases s20850 : a<20850
          ·
            exact List.all_eq_true.mp relieftagbinding20826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20898 : a<20898
          ·
            exact List.all_eq_true.mp relieftagbinding20874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20898 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20970 : a<20970
        ·
          by_cases s20946 : a<20946
          ·
            exact List.all_eq_true.mp relieftagbinding20922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20994 : a<20994
          ·
            exact List.all_eq_true.mp relieftagbinding20970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
