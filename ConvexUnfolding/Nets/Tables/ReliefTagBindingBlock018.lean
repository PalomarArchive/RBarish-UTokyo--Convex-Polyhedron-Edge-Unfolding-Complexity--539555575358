module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding13500 : (List.range' 13500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13524 : (List.range' 13524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13548 : (List.range' 13548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13572 : (List.range' 13572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13596 : (List.range' 13596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13620 : (List.range' 13620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13644 : (List.range' 13644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13668 : (List.range' 13668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13692 : (List.range' 13692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13716 : (List.range' 13716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13740 : (List.range' 13740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13764 : (List.range' 13764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13788 : (List.range' 13788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13812 : (List.range' 13812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13836 : (List.range' 13836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13860 : (List.range' 13860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13884 : (List.range' 13884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13908 : (List.range' 13908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13932 : (List.range' 13932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13956 : (List.range' 13956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13980 : (List.range' 13980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14004 : (List.range' 14004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14028 : (List.range' 14028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14052 : (List.range' 14052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14076 : (List.range' 14076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14100 : (List.range' 14100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14124 : (List.range' 14124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14148 : (List.range' 14148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14172 : (List.range' 14172 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14196 : (List.range' 14196 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14220 : (List.range' 14220 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14244 : (List.range' 14244 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding18 (a : Nat) (lo : 13500≤a) (hi : a<14250) : quickTagTest a=true := by
  by_cases s13884 : a<13884
  ·
    by_cases s13692 : a<13692
    ·
      by_cases s13596 : a<13596
      ·
        by_cases s13548 : a<13548
        ·
          by_cases s13524 : a<13524
          ·
            exact List.all_eq_true.mp relieftagbinding13500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13572 : a<13572
          ·
            exact List.all_eq_true.mp relieftagbinding13548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13644 : a<13644
        ·
          by_cases s13620 : a<13620
          ·
            exact List.all_eq_true.mp relieftagbinding13596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13668 : a<13668
          ·
            exact List.all_eq_true.mp relieftagbinding13644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13788 : a<13788
      ·
        by_cases s13740 : a<13740
        ·
          by_cases s13716 : a<13716
          ·
            exact List.all_eq_true.mp relieftagbinding13692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13764 : a<13764
          ·
            exact List.all_eq_true.mp relieftagbinding13740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13836 : a<13836
        ·
          by_cases s13812 : a<13812
          ·
            exact List.all_eq_true.mp relieftagbinding13788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13860 : a<13860
          ·
            exact List.all_eq_true.mp relieftagbinding13836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14076 : a<14076
    ·
      by_cases s13980 : a<13980
      ·
        by_cases s13932 : a<13932
        ·
          by_cases s13908 : a<13908
          ·
            exact List.all_eq_true.mp relieftagbinding13884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13956 : a<13956
          ·
            exact List.all_eq_true.mp relieftagbinding13932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14028 : a<14028
        ·
          by_cases s14004 : a<14004
          ·
            exact List.all_eq_true.mp relieftagbinding13980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14052 : a<14052
          ·
            exact List.all_eq_true.mp relieftagbinding14028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14172 : a<14172
      ·
        by_cases s14124 : a<14124
        ·
          by_cases s14100 : a<14100
          ·
            exact List.all_eq_true.mp relieftagbinding14076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14148 : a<14148
          ·
            exact List.all_eq_true.mp relieftagbinding14124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14220 : a<14220
        ·
          by_cases s14196 : a<14196
          ·
            exact List.all_eq_true.mp relieftagbinding14172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14244 : a<14244
          ·
            exact List.all_eq_true.mp relieftagbinding14220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
