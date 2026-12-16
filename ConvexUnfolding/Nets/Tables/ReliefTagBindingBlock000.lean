module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding0 : (List.range' 0 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24 : (List.range' 24 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding48 : (List.range' 48 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding72 : (List.range' 72 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding96 : (List.range' 96 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding120 : (List.range' 120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding144 : (List.range' 144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding168 : (List.range' 168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding192 : (List.range' 192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding216 : (List.range' 216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding240 : (List.range' 240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding264 : (List.range' 264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding288 : (List.range' 288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding312 : (List.range' 312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding336 : (List.range' 336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding360 : (List.range' 360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding384 : (List.range' 384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding408 : (List.range' 408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding432 : (List.range' 432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding456 : (List.range' 456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding480 : (List.range' 480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding504 : (List.range' 504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding528 : (List.range' 528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding552 : (List.range' 552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding576 : (List.range' 576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding600 : (List.range' 600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding624 : (List.range' 624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding648 : (List.range' 648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding672 : (List.range' 672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding696 : (List.range' 696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding720 : (List.range' 720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding744 : (List.range' 744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding0 (a : Nat) (lo : 0≤a) (hi : a<750) : quickTagTest a=true := by
  by_cases s384 : a<384
  ·
    by_cases s192 : a<192
    ·
      by_cases s96 : a<96
      ·
        by_cases s48 : a<48
        ·
          by_cases s24 : a<24
          ·
            exact List.all_eq_true.mp relieftagbinding0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s72 : a<72
          ·
            exact List.all_eq_true.mp relieftagbinding48 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding72 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s144 : a<144
        ·
          by_cases s120 : a<120
          ·
            exact List.all_eq_true.mp relieftagbinding96 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s168 : a<168
          ·
            exact List.all_eq_true.mp relieftagbinding144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s288 : a<288
      ·
        by_cases s240 : a<240
        ·
          by_cases s216 : a<216
          ·
            exact List.all_eq_true.mp relieftagbinding192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s264 : a<264
          ·
            exact List.all_eq_true.mp relieftagbinding240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s336 : a<336
        ·
          by_cases s312 : a<312
          ·
            exact List.all_eq_true.mp relieftagbinding288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s360 : a<360
          ·
            exact List.all_eq_true.mp relieftagbinding336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s576 : a<576
    ·
      by_cases s480 : a<480
      ·
        by_cases s432 : a<432
        ·
          by_cases s408 : a<408
          ·
            exact List.all_eq_true.mp relieftagbinding384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s456 : a<456
          ·
            exact List.all_eq_true.mp relieftagbinding432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s528 : a<528
        ·
          by_cases s504 : a<504
          ·
            exact List.all_eq_true.mp relieftagbinding480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s552 : a<552
          ·
            exact List.all_eq_true.mp relieftagbinding528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s672 : a<672
      ·
        by_cases s624 : a<624
        ·
          by_cases s600 : a<600
          ·
            exact List.all_eq_true.mp relieftagbinding576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s648 : a<648
          ·
            exact List.all_eq_true.mp relieftagbinding624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s720 : a<720
        ·
          by_cases s696 : a<696
          ·
            exact List.all_eq_true.mp relieftagbinding672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s744 : a<744
          ·
            exact List.all_eq_true.mp relieftagbinding720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
