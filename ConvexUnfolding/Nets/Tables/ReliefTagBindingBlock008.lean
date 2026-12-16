module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding6000 : (List.range' 6000 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6024 : (List.range' 6024 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6048 : (List.range' 6048 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6072 : (List.range' 6072 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6096 : (List.range' 6096 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6120 : (List.range' 6120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6144 : (List.range' 6144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6168 : (List.range' 6168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6192 : (List.range' 6192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6216 : (List.range' 6216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6240 : (List.range' 6240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6264 : (List.range' 6264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6288 : (List.range' 6288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6312 : (List.range' 6312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6336 : (List.range' 6336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6360 : (List.range' 6360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6384 : (List.range' 6384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6408 : (List.range' 6408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6432 : (List.range' 6432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6456 : (List.range' 6456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6480 : (List.range' 6480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6504 : (List.range' 6504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6528 : (List.range' 6528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6552 : (List.range' 6552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6576 : (List.range' 6576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6600 : (List.range' 6600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6624 : (List.range' 6624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6648 : (List.range' 6648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6672 : (List.range' 6672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6696 : (List.range' 6696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6720 : (List.range' 6720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6744 : (List.range' 6744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding8 (a : Nat) (lo : 6000≤a) (hi : a<6750) : quickTagTest a=true := by
  by_cases s6384 : a<6384
  ·
    by_cases s6192 : a<6192
    ·
      by_cases s6096 : a<6096
      ·
        by_cases s6048 : a<6048
        ·
          by_cases s6024 : a<6024
          ·
            exact List.all_eq_true.mp relieftagbinding6000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6072 : a<6072
          ·
            exact List.all_eq_true.mp relieftagbinding6048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6144 : a<6144
        ·
          by_cases s6120 : a<6120
          ·
            exact List.all_eq_true.mp relieftagbinding6096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6168 : a<6168
          ·
            exact List.all_eq_true.mp relieftagbinding6144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6288 : a<6288
      ·
        by_cases s6240 : a<6240
        ·
          by_cases s6216 : a<6216
          ·
            exact List.all_eq_true.mp relieftagbinding6192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6264 : a<6264
          ·
            exact List.all_eq_true.mp relieftagbinding6240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6336 : a<6336
        ·
          by_cases s6312 : a<6312
          ·
            exact List.all_eq_true.mp relieftagbinding6288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6360 : a<6360
          ·
            exact List.all_eq_true.mp relieftagbinding6336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6576 : a<6576
    ·
      by_cases s6480 : a<6480
      ·
        by_cases s6432 : a<6432
        ·
          by_cases s6408 : a<6408
          ·
            exact List.all_eq_true.mp relieftagbinding6384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6456 : a<6456
          ·
            exact List.all_eq_true.mp relieftagbinding6432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6528 : a<6528
        ·
          by_cases s6504 : a<6504
          ·
            exact List.all_eq_true.mp relieftagbinding6480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6552 : a<6552
          ·
            exact List.all_eq_true.mp relieftagbinding6528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6672 : a<6672
      ·
        by_cases s6624 : a<6624
        ·
          by_cases s6600 : a<6600
          ·
            exact List.all_eq_true.mp relieftagbinding6576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6648 : a<6648
          ·
            exact List.all_eq_true.mp relieftagbinding6624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6720 : a<6720
        ·
          by_cases s6696 : a<6696
          ·
            exact List.all_eq_true.mp relieftagbinding6672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6744 : a<6744
          ·
            exact List.all_eq_true.mp relieftagbinding6720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
