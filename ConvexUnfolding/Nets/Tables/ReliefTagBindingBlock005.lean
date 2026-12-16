module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding3750 : (List.range' 3750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3774 : (List.range' 3774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3798 : (List.range' 3798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3822 : (List.range' 3822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3846 : (List.range' 3846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3870 : (List.range' 3870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3894 : (List.range' 3894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3918 : (List.range' 3918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3942 : (List.range' 3942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3966 : (List.range' 3966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding3990 : (List.range' 3990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4014 : (List.range' 4014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4038 : (List.range' 4038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4062 : (List.range' 4062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4086 : (List.range' 4086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4110 : (List.range' 4110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4134 : (List.range' 4134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4158 : (List.range' 4158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4182 : (List.range' 4182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4206 : (List.range' 4206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4230 : (List.range' 4230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4254 : (List.range' 4254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4278 : (List.range' 4278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4302 : (List.range' 4302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4326 : (List.range' 4326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4350 : (List.range' 4350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4374 : (List.range' 4374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4398 : (List.range' 4398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4422 : (List.range' 4422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4446 : (List.range' 4446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4470 : (List.range' 4470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4494 : (List.range' 4494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding5 (a : Nat) (lo : 3750≤a) (hi : a<4500) : quickTagTest a=true := by
  by_cases s4134 : a<4134
  ·
    by_cases s3942 : a<3942
    ·
      by_cases s3846 : a<3846
      ·
        by_cases s3798 : a<3798
        ·
          by_cases s3774 : a<3774
          ·
            exact List.all_eq_true.mp relieftagbinding3750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3822 : a<3822
          ·
            exact List.all_eq_true.mp relieftagbinding3798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3894 : a<3894
        ·
          by_cases s3870 : a<3870
          ·
            exact List.all_eq_true.mp relieftagbinding3846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3918 : a<3918
          ·
            exact List.all_eq_true.mp relieftagbinding3894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4038 : a<4038
      ·
        by_cases s3990 : a<3990
        ·
          by_cases s3966 : a<3966
          ·
            exact List.all_eq_true.mp relieftagbinding3942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding3966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4014 : a<4014
          ·
            exact List.all_eq_true.mp relieftagbinding3990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4086 : a<4086
        ·
          by_cases s4062 : a<4062
          ·
            exact List.all_eq_true.mp relieftagbinding4038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4110 : a<4110
          ·
            exact List.all_eq_true.mp relieftagbinding4086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4326 : a<4326
    ·
      by_cases s4230 : a<4230
      ·
        by_cases s4182 : a<4182
        ·
          by_cases s4158 : a<4158
          ·
            exact List.all_eq_true.mp relieftagbinding4134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4206 : a<4206
          ·
            exact List.all_eq_true.mp relieftagbinding4182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4278 : a<4278
        ·
          by_cases s4254 : a<4254
          ·
            exact List.all_eq_true.mp relieftagbinding4230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4302 : a<4302
          ·
            exact List.all_eq_true.mp relieftagbinding4278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4422 : a<4422
      ·
        by_cases s4374 : a<4374
        ·
          by_cases s4350 : a<4350
          ·
            exact List.all_eq_true.mp relieftagbinding4326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4398 : a<4398
          ·
            exact List.all_eq_true.mp relieftagbinding4374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4470 : a<4470
        ·
          by_cases s4446 : a<4446
          ·
            exact List.all_eq_true.mp relieftagbinding4422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4494 : a<4494
          ·
            exact List.all_eq_true.mp relieftagbinding4470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
