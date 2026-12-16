module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding21750 : (List.range' 21750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21774 : (List.range' 21774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21798 : (List.range' 21798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21822 : (List.range' 21822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21846 : (List.range' 21846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21870 : (List.range' 21870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21894 : (List.range' 21894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21918 : (List.range' 21918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21942 : (List.range' 21942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21966 : (List.range' 21966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21990 : (List.range' 21990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22014 : (List.range' 22014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22038 : (List.range' 22038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22062 : (List.range' 22062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22086 : (List.range' 22086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22110 : (List.range' 22110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22134 : (List.range' 22134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22158 : (List.range' 22158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22182 : (List.range' 22182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22206 : (List.range' 22206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22230 : (List.range' 22230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22254 : (List.range' 22254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22278 : (List.range' 22278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22302 : (List.range' 22302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22326 : (List.range' 22326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22350 : (List.range' 22350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22374 : (List.range' 22374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22398 : (List.range' 22398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22422 : (List.range' 22422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22446 : (List.range' 22446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22470 : (List.range' 22470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22494 : (List.range' 22494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding29 (a : Nat) (lo : 21750≤a) (hi : a<22500) : quickTagTest a=true := by
  by_cases s22134 : a<22134
  ·
    by_cases s21942 : a<21942
    ·
      by_cases s21846 : a<21846
      ·
        by_cases s21798 : a<21798
        ·
          by_cases s21774 : a<21774
          ·
            exact List.all_eq_true.mp relieftagbinding21750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21822 : a<21822
          ·
            exact List.all_eq_true.mp relieftagbinding21798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21894 : a<21894
        ·
          by_cases s21870 : a<21870
          ·
            exact List.all_eq_true.mp relieftagbinding21846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21918 : a<21918
          ·
            exact List.all_eq_true.mp relieftagbinding21894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s22038 : a<22038
      ·
        by_cases s21990 : a<21990
        ·
          by_cases s21966 : a<21966
          ·
            exact List.all_eq_true.mp relieftagbinding21942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22014 : a<22014
          ·
            exact List.all_eq_true.mp relieftagbinding21990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22086 : a<22086
        ·
          by_cases s22062 : a<22062
          ·
            exact List.all_eq_true.mp relieftagbinding22038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22110 : a<22110
          ·
            exact List.all_eq_true.mp relieftagbinding22086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s22326 : a<22326
    ·
      by_cases s22230 : a<22230
      ·
        by_cases s22182 : a<22182
        ·
          by_cases s22158 : a<22158
          ·
            exact List.all_eq_true.mp relieftagbinding22134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22206 : a<22206
          ·
            exact List.all_eq_true.mp relieftagbinding22182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22278 : a<22278
        ·
          by_cases s22254 : a<22254
          ·
            exact List.all_eq_true.mp relieftagbinding22230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22302 : a<22302
          ·
            exact List.all_eq_true.mp relieftagbinding22278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s22422 : a<22422
      ·
        by_cases s22374 : a<22374
        ·
          by_cases s22350 : a<22350
          ·
            exact List.all_eq_true.mp relieftagbinding22326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22398 : a<22398
          ·
            exact List.all_eq_true.mp relieftagbinding22374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22470 : a<22470
        ·
          by_cases s22446 : a<22446
          ·
            exact List.all_eq_true.mp relieftagbinding22422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22494 : a<22494
          ·
            exact List.all_eq_true.mp relieftagbinding22470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
