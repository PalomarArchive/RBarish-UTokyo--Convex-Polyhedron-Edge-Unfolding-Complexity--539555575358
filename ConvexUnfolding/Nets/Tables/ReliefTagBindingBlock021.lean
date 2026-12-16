module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding15750 : (List.range' 15750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15774 : (List.range' 15774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15798 : (List.range' 15798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15822 : (List.range' 15822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15846 : (List.range' 15846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15870 : (List.range' 15870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15894 : (List.range' 15894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15918 : (List.range' 15918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15942 : (List.range' 15942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15966 : (List.range' 15966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15990 : (List.range' 15990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16014 : (List.range' 16014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16038 : (List.range' 16038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16062 : (List.range' 16062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16086 : (List.range' 16086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16110 : (List.range' 16110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16134 : (List.range' 16134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16158 : (List.range' 16158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16182 : (List.range' 16182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16206 : (List.range' 16206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16230 : (List.range' 16230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16254 : (List.range' 16254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16278 : (List.range' 16278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16302 : (List.range' 16302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16326 : (List.range' 16326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16350 : (List.range' 16350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16374 : (List.range' 16374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16398 : (List.range' 16398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16422 : (List.range' 16422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16446 : (List.range' 16446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16470 : (List.range' 16470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16494 : (List.range' 16494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding21 (a : Nat) (lo : 15750≤a) (hi : a<16500) : quickTagTest a=true := by
  by_cases s16134 : a<16134
  ·
    by_cases s15942 : a<15942
    ·
      by_cases s15846 : a<15846
      ·
        by_cases s15798 : a<15798
        ·
          by_cases s15774 : a<15774
          ·
            exact List.all_eq_true.mp relieftagbinding15750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15822 : a<15822
          ·
            exact List.all_eq_true.mp relieftagbinding15798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15894 : a<15894
        ·
          by_cases s15870 : a<15870
          ·
            exact List.all_eq_true.mp relieftagbinding15846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15918 : a<15918
          ·
            exact List.all_eq_true.mp relieftagbinding15894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s16038 : a<16038
      ·
        by_cases s15990 : a<15990
        ·
          by_cases s15966 : a<15966
          ·
            exact List.all_eq_true.mp relieftagbinding15942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16014 : a<16014
          ·
            exact List.all_eq_true.mp relieftagbinding15990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16086 : a<16086
        ·
          by_cases s16062 : a<16062
          ·
            exact List.all_eq_true.mp relieftagbinding16038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16110 : a<16110
          ·
            exact List.all_eq_true.mp relieftagbinding16086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s16326 : a<16326
    ·
      by_cases s16230 : a<16230
      ·
        by_cases s16182 : a<16182
        ·
          by_cases s16158 : a<16158
          ·
            exact List.all_eq_true.mp relieftagbinding16134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16206 : a<16206
          ·
            exact List.all_eq_true.mp relieftagbinding16182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16278 : a<16278
        ·
          by_cases s16254 : a<16254
          ·
            exact List.all_eq_true.mp relieftagbinding16230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16302 : a<16302
          ·
            exact List.all_eq_true.mp relieftagbinding16278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s16422 : a<16422
      ·
        by_cases s16374 : a<16374
        ·
          by_cases s16350 : a<16350
          ·
            exact List.all_eq_true.mp relieftagbinding16326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16398 : a<16398
          ·
            exact List.all_eq_true.mp relieftagbinding16374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16470 : a<16470
        ·
          by_cases s16446 : a<16446
          ·
            exact List.all_eq_true.mp relieftagbinding16422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16494 : a<16494
          ·
            exact List.all_eq_true.mp relieftagbinding16470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
