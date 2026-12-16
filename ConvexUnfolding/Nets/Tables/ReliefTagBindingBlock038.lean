module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding28500 : (List.range' 28500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28524 : (List.range' 28524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28548 : (List.range' 28548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28572 : (List.range' 28572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28596 : (List.range' 28596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28620 : (List.range' 28620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28644 : (List.range' 28644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28668 : (List.range' 28668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28692 : (List.range' 28692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28716 : (List.range' 28716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28740 : (List.range' 28740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28764 : (List.range' 28764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28788 : (List.range' 28788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28812 : (List.range' 28812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28836 : (List.range' 28836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28860 : (List.range' 28860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28884 : (List.range' 28884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28908 : (List.range' 28908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28932 : (List.range' 28932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28956 : (List.range' 28956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28980 : (List.range' 28980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29004 : (List.range' 29004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29028 : (List.range' 29028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29052 : (List.range' 29052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29076 : (List.range' 29076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29100 : (List.range' 29100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29124 : (List.range' 29124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29148 : (List.range' 29148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29172 : (List.range' 29172 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29196 : (List.range' 29196 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29220 : (List.range' 29220 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29244 : (List.range' 29244 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding38 (a : Nat) (lo : 28500≤a) (hi : a<29250) : quickTagTest a=true := by
  by_cases s28884 : a<28884
  ·
    by_cases s28692 : a<28692
    ·
      by_cases s28596 : a<28596
      ·
        by_cases s28548 : a<28548
        ·
          by_cases s28524 : a<28524
          ·
            exact List.all_eq_true.mp relieftagbinding28500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28572 : a<28572
          ·
            exact List.all_eq_true.mp relieftagbinding28548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28644 : a<28644
        ·
          by_cases s28620 : a<28620
          ·
            exact List.all_eq_true.mp relieftagbinding28596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28668 : a<28668
          ·
            exact List.all_eq_true.mp relieftagbinding28644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28788 : a<28788
      ·
        by_cases s28740 : a<28740
        ·
          by_cases s28716 : a<28716
          ·
            exact List.all_eq_true.mp relieftagbinding28692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28764 : a<28764
          ·
            exact List.all_eq_true.mp relieftagbinding28740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28836 : a<28836
        ·
          by_cases s28812 : a<28812
          ·
            exact List.all_eq_true.mp relieftagbinding28788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28860 : a<28860
          ·
            exact List.all_eq_true.mp relieftagbinding28836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s29076 : a<29076
    ·
      by_cases s28980 : a<28980
      ·
        by_cases s28932 : a<28932
        ·
          by_cases s28908 : a<28908
          ·
            exact List.all_eq_true.mp relieftagbinding28884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28956 : a<28956
          ·
            exact List.all_eq_true.mp relieftagbinding28932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29028 : a<29028
        ·
          by_cases s29004 : a<29004
          ·
            exact List.all_eq_true.mp relieftagbinding28980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29052 : a<29052
          ·
            exact List.all_eq_true.mp relieftagbinding29028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s29172 : a<29172
      ·
        by_cases s29124 : a<29124
        ·
          by_cases s29100 : a<29100
          ·
            exact List.all_eq_true.mp relieftagbinding29076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29148 : a<29148
          ·
            exact List.all_eq_true.mp relieftagbinding29124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29220 : a<29220
        ·
          by_cases s29196 : a<29196
          ·
            exact List.all_eq_true.mp relieftagbinding29172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29244 : a<29244
          ·
            exact List.all_eq_true.mp relieftagbinding29220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
