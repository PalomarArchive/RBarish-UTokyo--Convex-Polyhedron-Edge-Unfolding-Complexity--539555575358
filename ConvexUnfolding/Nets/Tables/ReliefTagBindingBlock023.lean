module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding17250 : (List.range' 17250 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17274 : (List.range' 17274 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17298 : (List.range' 17298 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17322 : (List.range' 17322 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17346 : (List.range' 17346 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17370 : (List.range' 17370 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17394 : (List.range' 17394 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17418 : (List.range' 17418 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17442 : (List.range' 17442 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17466 : (List.range' 17466 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17490 : (List.range' 17490 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17514 : (List.range' 17514 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17538 : (List.range' 17538 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17562 : (List.range' 17562 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17586 : (List.range' 17586 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17610 : (List.range' 17610 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17634 : (List.range' 17634 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17658 : (List.range' 17658 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17682 : (List.range' 17682 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17706 : (List.range' 17706 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17730 : (List.range' 17730 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17754 : (List.range' 17754 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17778 : (List.range' 17778 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17802 : (List.range' 17802 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17826 : (List.range' 17826 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17850 : (List.range' 17850 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17874 : (List.range' 17874 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17898 : (List.range' 17898 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17922 : (List.range' 17922 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17946 : (List.range' 17946 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17970 : (List.range' 17970 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17994 : (List.range' 17994 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding23 (a : Nat) (lo : 17250≤a) (hi : a<18000) : quickTagTest a=true := by
  by_cases s17634 : a<17634
  ·
    by_cases s17442 : a<17442
    ·
      by_cases s17346 : a<17346
      ·
        by_cases s17298 : a<17298
        ·
          by_cases s17274 : a<17274
          ·
            exact List.all_eq_true.mp relieftagbinding17250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17322 : a<17322
          ·
            exact List.all_eq_true.mp relieftagbinding17298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17394 : a<17394
        ·
          by_cases s17370 : a<17370
          ·
            exact List.all_eq_true.mp relieftagbinding17346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17418 : a<17418
          ·
            exact List.all_eq_true.mp relieftagbinding17394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s17538 : a<17538
      ·
        by_cases s17490 : a<17490
        ·
          by_cases s17466 : a<17466
          ·
            exact List.all_eq_true.mp relieftagbinding17442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17514 : a<17514
          ·
            exact List.all_eq_true.mp relieftagbinding17490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17586 : a<17586
        ·
          by_cases s17562 : a<17562
          ·
            exact List.all_eq_true.mp relieftagbinding17538 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17562 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17610 : a<17610
          ·
            exact List.all_eq_true.mp relieftagbinding17586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s17826 : a<17826
    ·
      by_cases s17730 : a<17730
      ·
        by_cases s17682 : a<17682
        ·
          by_cases s17658 : a<17658
          ·
            exact List.all_eq_true.mp relieftagbinding17634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17706 : a<17706
          ·
            exact List.all_eq_true.mp relieftagbinding17682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17778 : a<17778
        ·
          by_cases s17754 : a<17754
          ·
            exact List.all_eq_true.mp relieftagbinding17730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17754 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17802 : a<17802
          ·
            exact List.all_eq_true.mp relieftagbinding17778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s17922 : a<17922
      ·
        by_cases s17874 : a<17874
        ·
          by_cases s17850 : a<17850
          ·
            exact List.all_eq_true.mp relieftagbinding17826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17898 : a<17898
          ·
            exact List.all_eq_true.mp relieftagbinding17874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17898 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17970 : a<17970
        ·
          by_cases s17946 : a<17946
          ·
            exact List.all_eq_true.mp relieftagbinding17922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17994 : a<17994
          ·
            exact List.all_eq_true.mp relieftagbinding17970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
