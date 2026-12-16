module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding16500 : (List.range' 16500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16524 : (List.range' 16524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16548 : (List.range' 16548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16572 : (List.range' 16572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16596 : (List.range' 16596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16620 : (List.range' 16620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16644 : (List.range' 16644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16668 : (List.range' 16668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16692 : (List.range' 16692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16716 : (List.range' 16716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16740 : (List.range' 16740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16764 : (List.range' 16764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16788 : (List.range' 16788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16812 : (List.range' 16812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16836 : (List.range' 16836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16860 : (List.range' 16860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16884 : (List.range' 16884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16908 : (List.range' 16908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16932 : (List.range' 16932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16956 : (List.range' 16956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding16980 : (List.range' 16980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17004 : (List.range' 17004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17028 : (List.range' 17028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17052 : (List.range' 17052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17076 : (List.range' 17076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17100 : (List.range' 17100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17124 : (List.range' 17124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17148 : (List.range' 17148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17172 : (List.range' 17172 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17196 : (List.range' 17196 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17220 : (List.range' 17220 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding17244 : (List.range' 17244 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding22 (a : Nat) (lo : 16500≤a) (hi : a<17250) : quickTagTest a=true := by
  by_cases s16884 : a<16884
  ·
    by_cases s16692 : a<16692
    ·
      by_cases s16596 : a<16596
      ·
        by_cases s16548 : a<16548
        ·
          by_cases s16524 : a<16524
          ·
            exact List.all_eq_true.mp relieftagbinding16500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16572 : a<16572
          ·
            exact List.all_eq_true.mp relieftagbinding16548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16644 : a<16644
        ·
          by_cases s16620 : a<16620
          ·
            exact List.all_eq_true.mp relieftagbinding16596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16668 : a<16668
          ·
            exact List.all_eq_true.mp relieftagbinding16644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s16788 : a<16788
      ·
        by_cases s16740 : a<16740
        ·
          by_cases s16716 : a<16716
          ·
            exact List.all_eq_true.mp relieftagbinding16692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16764 : a<16764
          ·
            exact List.all_eq_true.mp relieftagbinding16740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16836 : a<16836
        ·
          by_cases s16812 : a<16812
          ·
            exact List.all_eq_true.mp relieftagbinding16788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16860 : a<16860
          ·
            exact List.all_eq_true.mp relieftagbinding16836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s17076 : a<17076
    ·
      by_cases s16980 : a<16980
      ·
        by_cases s16932 : a<16932
        ·
          by_cases s16908 : a<16908
          ·
            exact List.all_eq_true.mp relieftagbinding16884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16956 : a<16956
          ·
            exact List.all_eq_true.mp relieftagbinding16932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding16956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17028 : a<17028
        ·
          by_cases s17004 : a<17004
          ·
            exact List.all_eq_true.mp relieftagbinding16980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17052 : a<17052
          ·
            exact List.all_eq_true.mp relieftagbinding17028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s17172 : a<17172
      ·
        by_cases s17124 : a<17124
        ·
          by_cases s17100 : a<17100
          ·
            exact List.all_eq_true.mp relieftagbinding17076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17148 : a<17148
          ·
            exact List.all_eq_true.mp relieftagbinding17124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17220 : a<17220
        ·
          by_cases s17196 : a<17196
          ·
            exact List.all_eq_true.mp relieftagbinding17172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17244 : a<17244
          ·
            exact List.all_eq_true.mp relieftagbinding17220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding17244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
