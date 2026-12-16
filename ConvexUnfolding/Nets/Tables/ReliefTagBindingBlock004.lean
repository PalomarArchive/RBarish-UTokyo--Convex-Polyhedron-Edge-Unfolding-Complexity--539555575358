module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding3000 : (List.range' 3000 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3024 : (List.range' 3024 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3048 : (List.range' 3048 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3072 : (List.range' 3072 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3096 : (List.range' 3096 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3120 : (List.range' 3120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3144 : (List.range' 3144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3168 : (List.range' 3168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3192 : (List.range' 3192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3216 : (List.range' 3216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3240 : (List.range' 3240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3264 : (List.range' 3264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3288 : (List.range' 3288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3312 : (List.range' 3312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3336 : (List.range' 3336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3360 : (List.range' 3360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3384 : (List.range' 3384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3408 : (List.range' 3408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3432 : (List.range' 3432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3456 : (List.range' 3456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3480 : (List.range' 3480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3504 : (List.range' 3504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3528 : (List.range' 3528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3552 : (List.range' 3552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3576 : (List.range' 3576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3600 : (List.range' 3600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3624 : (List.range' 3624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3648 : (List.range' 3648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3672 : (List.range' 3672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3696 : (List.range' 3696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3720 : (List.range' 3720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3744 : (List.range' 3744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding4 (a : Nat) (lo : 3000≤a) (hi : a<3750) : quickTagTest a=true := by
  by_cases s3384 : a<3384
  ·
    by_cases s3192 : a<3192
    ·
      by_cases s3096 : a<3096
      ·
        by_cases s3048 : a<3048
        ·
          by_cases s3024 : a<3024
          ·
            exact List.all_eq_true.mp relieftagbinding3000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3072 : a<3072
          ·
            exact List.all_eq_true.mp relieftagbinding3048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3144 : a<3144
        ·
          by_cases s3120 : a<3120
          ·
            exact List.all_eq_true.mp relieftagbinding3096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3168 : a<3168
          ·
            exact List.all_eq_true.mp relieftagbinding3144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3288 : a<3288
      ·
        by_cases s3240 : a<3240
        ·
          by_cases s3216 : a<3216
          ·
            exact List.all_eq_true.mp relieftagbinding3192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3264 : a<3264
          ·
            exact List.all_eq_true.mp relieftagbinding3240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3336 : a<3336
        ·
          by_cases s3312 : a<3312
          ·
            exact List.all_eq_true.mp relieftagbinding3288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3360 : a<3360
          ·
            exact List.all_eq_true.mp relieftagbinding3336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3576 : a<3576
    ·
      by_cases s3480 : a<3480
      ·
        by_cases s3432 : a<3432
        ·
          by_cases s3408 : a<3408
          ·
            exact List.all_eq_true.mp relieftagbinding3384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3456 : a<3456
          ·
            exact List.all_eq_true.mp relieftagbinding3432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3528 : a<3528
        ·
          by_cases s3504 : a<3504
          ·
            exact List.all_eq_true.mp relieftagbinding3480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3552 : a<3552
          ·
            exact List.all_eq_true.mp relieftagbinding3528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3672 : a<3672
      ·
        by_cases s3624 : a<3624
        ·
          by_cases s3600 : a<3600
          ·
            exact List.all_eq_true.mp relieftagbinding3576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3648 : a<3648
          ·
            exact List.all_eq_true.mp relieftagbinding3624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3720 : a<3720
        ·
          by_cases s3696 : a<3696
          ·
            exact List.all_eq_true.mp relieftagbinding3672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3744 : a<3744
          ·
            exact List.all_eq_true.mp relieftagbinding3720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
