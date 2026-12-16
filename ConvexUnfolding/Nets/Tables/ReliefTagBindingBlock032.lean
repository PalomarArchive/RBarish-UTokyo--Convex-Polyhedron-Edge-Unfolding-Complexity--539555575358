module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding24000 : (List.range' 24000 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24024 : (List.range' 24024 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24048 : (List.range' 24048 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24072 : (List.range' 24072 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24096 : (List.range' 24096 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24120 : (List.range' 24120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24144 : (List.range' 24144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24168 : (List.range' 24168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24192 : (List.range' 24192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24216 : (List.range' 24216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24240 : (List.range' 24240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24264 : (List.range' 24264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24288 : (List.range' 24288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24312 : (List.range' 24312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24336 : (List.range' 24336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24360 : (List.range' 24360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24384 : (List.range' 24384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24408 : (List.range' 24408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24432 : (List.range' 24432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24456 : (List.range' 24456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24480 : (List.range' 24480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24504 : (List.range' 24504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24528 : (List.range' 24528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24552 : (List.range' 24552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24576 : (List.range' 24576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24600 : (List.range' 24600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24624 : (List.range' 24624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24648 : (List.range' 24648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24672 : (List.range' 24672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24696 : (List.range' 24696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24720 : (List.range' 24720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24744 : (List.range' 24744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding32 (a : Nat) (lo : 24000≤a) (hi : a<24750) : quickTagTest a=true := by
  by_cases s24384 : a<24384
  ·
    by_cases s24192 : a<24192
    ·
      by_cases s24096 : a<24096
      ·
        by_cases s24048 : a<24048
        ·
          by_cases s24024 : a<24024
          ·
            exact List.all_eq_true.mp relieftagbinding24000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24072 : a<24072
          ·
            exact List.all_eq_true.mp relieftagbinding24048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24144 : a<24144
        ·
          by_cases s24120 : a<24120
          ·
            exact List.all_eq_true.mp relieftagbinding24096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24168 : a<24168
          ·
            exact List.all_eq_true.mp relieftagbinding24144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s24288 : a<24288
      ·
        by_cases s24240 : a<24240
        ·
          by_cases s24216 : a<24216
          ·
            exact List.all_eq_true.mp relieftagbinding24192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24264 : a<24264
          ·
            exact List.all_eq_true.mp relieftagbinding24240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24336 : a<24336
        ·
          by_cases s24312 : a<24312
          ·
            exact List.all_eq_true.mp relieftagbinding24288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24360 : a<24360
          ·
            exact List.all_eq_true.mp relieftagbinding24336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s24576 : a<24576
    ·
      by_cases s24480 : a<24480
      ·
        by_cases s24432 : a<24432
        ·
          by_cases s24408 : a<24408
          ·
            exact List.all_eq_true.mp relieftagbinding24384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24456 : a<24456
          ·
            exact List.all_eq_true.mp relieftagbinding24432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24528 : a<24528
        ·
          by_cases s24504 : a<24504
          ·
            exact List.all_eq_true.mp relieftagbinding24480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24552 : a<24552
          ·
            exact List.all_eq_true.mp relieftagbinding24528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s24672 : a<24672
      ·
        by_cases s24624 : a<24624
        ·
          by_cases s24600 : a<24600
          ·
            exact List.all_eq_true.mp relieftagbinding24576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24648 : a<24648
          ·
            exact List.all_eq_true.mp relieftagbinding24624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24720 : a<24720
        ·
          by_cases s24696 : a<24696
          ·
            exact List.all_eq_true.mp relieftagbinding24672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24744 : a<24744
          ·
            exact List.all_eq_true.mp relieftagbinding24720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
