module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding18750 : (List.range' 18750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18774 : (List.range' 18774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18798 : (List.range' 18798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18822 : (List.range' 18822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18846 : (List.range' 18846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18870 : (List.range' 18870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18894 : (List.range' 18894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18918 : (List.range' 18918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18942 : (List.range' 18942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18966 : (List.range' 18966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18990 : (List.range' 18990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19014 : (List.range' 19014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19038 : (List.range' 19038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19062 : (List.range' 19062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19086 : (List.range' 19086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19110 : (List.range' 19110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19134 : (List.range' 19134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19158 : (List.range' 19158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19182 : (List.range' 19182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19206 : (List.range' 19206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19230 : (List.range' 19230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19254 : (List.range' 19254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19278 : (List.range' 19278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19302 : (List.range' 19302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19326 : (List.range' 19326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19350 : (List.range' 19350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19374 : (List.range' 19374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19398 : (List.range' 19398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19422 : (List.range' 19422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19446 : (List.range' 19446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19470 : (List.range' 19470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19494 : (List.range' 19494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding25 (a : Nat) (lo : 18750≤a) (hi : a<19500) : quickTagTest a=true := by
  by_cases s19134 : a<19134
  ·
    by_cases s18942 : a<18942
    ·
      by_cases s18846 : a<18846
      ·
        by_cases s18798 : a<18798
        ·
          by_cases s18774 : a<18774
          ·
            exact List.all_eq_true.mp relieftagbinding18750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18822 : a<18822
          ·
            exact List.all_eq_true.mp relieftagbinding18798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18894 : a<18894
        ·
          by_cases s18870 : a<18870
          ·
            exact List.all_eq_true.mp relieftagbinding18846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18918 : a<18918
          ·
            exact List.all_eq_true.mp relieftagbinding18894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19038 : a<19038
      ·
        by_cases s18990 : a<18990
        ·
          by_cases s18966 : a<18966
          ·
            exact List.all_eq_true.mp relieftagbinding18942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19014 : a<19014
          ·
            exact List.all_eq_true.mp relieftagbinding18990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19086 : a<19086
        ·
          by_cases s19062 : a<19062
          ·
            exact List.all_eq_true.mp relieftagbinding19038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19110 : a<19110
          ·
            exact List.all_eq_true.mp relieftagbinding19086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s19326 : a<19326
    ·
      by_cases s19230 : a<19230
      ·
        by_cases s19182 : a<19182
        ·
          by_cases s19158 : a<19158
          ·
            exact List.all_eq_true.mp relieftagbinding19134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19206 : a<19206
          ·
            exact List.all_eq_true.mp relieftagbinding19182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19278 : a<19278
        ·
          by_cases s19254 : a<19254
          ·
            exact List.all_eq_true.mp relieftagbinding19230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19302 : a<19302
          ·
            exact List.all_eq_true.mp relieftagbinding19278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19422 : a<19422
      ·
        by_cases s19374 : a<19374
        ·
          by_cases s19350 : a<19350
          ·
            exact List.all_eq_true.mp relieftagbinding19326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19398 : a<19398
          ·
            exact List.all_eq_true.mp relieftagbinding19374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19470 : a<19470
        ·
          by_cases s19446 : a<19446
          ·
            exact List.all_eq_true.mp relieftagbinding19422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19494 : a<19494
          ·
            exact List.all_eq_true.mp relieftagbinding19470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
