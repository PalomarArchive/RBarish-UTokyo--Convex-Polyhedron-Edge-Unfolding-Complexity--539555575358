module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding30000 : (List.range' 30000 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30024 : (List.range' 30024 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30048 : (List.range' 30048 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30072 : (List.range' 30072 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30096 : (List.range' 30096 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30120 : (List.range' 30120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30144 : (List.range' 30144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30168 : (List.range' 30168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30192 : (List.range' 30192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30216 : (List.range' 30216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30240 : (List.range' 30240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30264 : (List.range' 30264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30288 : (List.range' 30288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30312 : (List.range' 30312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30336 : (List.range' 30336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30360 : (List.range' 30360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30384 : (List.range' 30384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30408 : (List.range' 30408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30432 : (List.range' 30432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30456 : (List.range' 30456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30480 : (List.range' 30480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30504 : (List.range' 30504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30528 : (List.range' 30528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30552 : (List.range' 30552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30576 : (List.range' 30576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30600 : (List.range' 30600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30624 : (List.range' 30624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30648 : (List.range' 30648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30672 : (List.range' 30672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30696 : (List.range' 30696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30720 : (List.range' 30720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30744 : (List.range' 30744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding40 (a : Nat) (lo : 30000≤a) (hi : a<30750) : quickTagTest a=true := by
  by_cases s30384 : a<30384
  ·
    by_cases s30192 : a<30192
    ·
      by_cases s30096 : a<30096
      ·
        by_cases s30048 : a<30048
        ·
          by_cases s30024 : a<30024
          ·
            exact List.all_eq_true.mp relieftagbinding30000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30072 : a<30072
          ·
            exact List.all_eq_true.mp relieftagbinding30048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30144 : a<30144
        ·
          by_cases s30120 : a<30120
          ·
            exact List.all_eq_true.mp relieftagbinding30096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30168 : a<30168
          ·
            exact List.all_eq_true.mp relieftagbinding30144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30288 : a<30288
      ·
        by_cases s30240 : a<30240
        ·
          by_cases s30216 : a<30216
          ·
            exact List.all_eq_true.mp relieftagbinding30192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30264 : a<30264
          ·
            exact List.all_eq_true.mp relieftagbinding30240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30336 : a<30336
        ·
          by_cases s30312 : a<30312
          ·
            exact List.all_eq_true.mp relieftagbinding30288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30360 : a<30360
          ·
            exact List.all_eq_true.mp relieftagbinding30336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30576 : a<30576
    ·
      by_cases s30480 : a<30480
      ·
        by_cases s30432 : a<30432
        ·
          by_cases s30408 : a<30408
          ·
            exact List.all_eq_true.mp relieftagbinding30384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30456 : a<30456
          ·
            exact List.all_eq_true.mp relieftagbinding30432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30528 : a<30528
        ·
          by_cases s30504 : a<30504
          ·
            exact List.all_eq_true.mp relieftagbinding30480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30552 : a<30552
          ·
            exact List.all_eq_true.mp relieftagbinding30528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30672 : a<30672
      ·
        by_cases s30624 : a<30624
        ·
          by_cases s30600 : a<30600
          ·
            exact List.all_eq_true.mp relieftagbinding30576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30648 : a<30648
          ·
            exact List.all_eq_true.mp relieftagbinding30624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30720 : a<30720
        ·
          by_cases s30696 : a<30696
          ·
            exact List.all_eq_true.mp relieftagbinding30672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30744 : a<30744
          ·
            exact List.all_eq_true.mp relieftagbinding30720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
