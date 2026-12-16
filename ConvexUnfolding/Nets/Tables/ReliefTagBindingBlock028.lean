module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding21000 : (List.range' 21000 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21024 : (List.range' 21024 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21048 : (List.range' 21048 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21072 : (List.range' 21072 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21096 : (List.range' 21096 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21120 : (List.range' 21120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21144 : (List.range' 21144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21168 : (List.range' 21168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21192 : (List.range' 21192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21216 : (List.range' 21216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21240 : (List.range' 21240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21264 : (List.range' 21264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21288 : (List.range' 21288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21312 : (List.range' 21312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21336 : (List.range' 21336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21360 : (List.range' 21360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21384 : (List.range' 21384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21408 : (List.range' 21408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21432 : (List.range' 21432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21456 : (List.range' 21456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21480 : (List.range' 21480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21504 : (List.range' 21504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21528 : (List.range' 21528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21552 : (List.range' 21552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21576 : (List.range' 21576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21600 : (List.range' 21600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21624 : (List.range' 21624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21648 : (List.range' 21648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21672 : (List.range' 21672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21696 : (List.range' 21696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21720 : (List.range' 21720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding21744 : (List.range' 21744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding28 (a : Nat) (lo : 21000≤a) (hi : a<21750) : quickTagTest a=true := by
  by_cases s21384 : a<21384
  ·
    by_cases s21192 : a<21192
    ·
      by_cases s21096 : a<21096
      ·
        by_cases s21048 : a<21048
        ·
          by_cases s21024 : a<21024
          ·
            exact List.all_eq_true.mp relieftagbinding21000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21072 : a<21072
          ·
            exact List.all_eq_true.mp relieftagbinding21048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21144 : a<21144
        ·
          by_cases s21120 : a<21120
          ·
            exact List.all_eq_true.mp relieftagbinding21096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21168 : a<21168
          ·
            exact List.all_eq_true.mp relieftagbinding21144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s21288 : a<21288
      ·
        by_cases s21240 : a<21240
        ·
          by_cases s21216 : a<21216
          ·
            exact List.all_eq_true.mp relieftagbinding21192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21264 : a<21264
          ·
            exact List.all_eq_true.mp relieftagbinding21240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21336 : a<21336
        ·
          by_cases s21312 : a<21312
          ·
            exact List.all_eq_true.mp relieftagbinding21288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21360 : a<21360
          ·
            exact List.all_eq_true.mp relieftagbinding21336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s21576 : a<21576
    ·
      by_cases s21480 : a<21480
      ·
        by_cases s21432 : a<21432
        ·
          by_cases s21408 : a<21408
          ·
            exact List.all_eq_true.mp relieftagbinding21384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21456 : a<21456
          ·
            exact List.all_eq_true.mp relieftagbinding21432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21528 : a<21528
        ·
          by_cases s21504 : a<21504
          ·
            exact List.all_eq_true.mp relieftagbinding21480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21552 : a<21552
          ·
            exact List.all_eq_true.mp relieftagbinding21528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s21672 : a<21672
      ·
        by_cases s21624 : a<21624
        ·
          by_cases s21600 : a<21600
          ·
            exact List.all_eq_true.mp relieftagbinding21576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21648 : a<21648
          ·
            exact List.all_eq_true.mp relieftagbinding21624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21720 : a<21720
        ·
          by_cases s21696 : a<21696
          ·
            exact List.all_eq_true.mp relieftagbinding21672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21744 : a<21744
          ·
            exact List.all_eq_true.mp relieftagbinding21720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding21744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
