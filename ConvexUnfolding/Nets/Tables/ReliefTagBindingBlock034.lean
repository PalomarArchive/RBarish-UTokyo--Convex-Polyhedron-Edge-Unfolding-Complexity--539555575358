module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding25500 : (List.range' 25500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25524 : (List.range' 25524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25548 : (List.range' 25548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25572 : (List.range' 25572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25596 : (List.range' 25596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25620 : (List.range' 25620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25644 : (List.range' 25644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25668 : (List.range' 25668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25692 : (List.range' 25692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25716 : (List.range' 25716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25740 : (List.range' 25740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25764 : (List.range' 25764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25788 : (List.range' 25788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25812 : (List.range' 25812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25836 : (List.range' 25836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25860 : (List.range' 25860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25884 : (List.range' 25884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25908 : (List.range' 25908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25932 : (List.range' 25932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25956 : (List.range' 25956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25980 : (List.range' 25980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26004 : (List.range' 26004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26028 : (List.range' 26028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26052 : (List.range' 26052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26076 : (List.range' 26076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26100 : (List.range' 26100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26124 : (List.range' 26124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26148 : (List.range' 26148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26172 : (List.range' 26172 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26196 : (List.range' 26196 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26220 : (List.range' 26220 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding26244 : (List.range' 26244 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding34 (a : Nat) (lo : 25500≤a) (hi : a<26250) : quickTagTest a=true := by
  by_cases s25884 : a<25884
  ·
    by_cases s25692 : a<25692
    ·
      by_cases s25596 : a<25596
      ·
        by_cases s25548 : a<25548
        ·
          by_cases s25524 : a<25524
          ·
            exact List.all_eq_true.mp relieftagbinding25500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25572 : a<25572
          ·
            exact List.all_eq_true.mp relieftagbinding25548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25644 : a<25644
        ·
          by_cases s25620 : a<25620
          ·
            exact List.all_eq_true.mp relieftagbinding25596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25668 : a<25668
          ·
            exact List.all_eq_true.mp relieftagbinding25644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25788 : a<25788
      ·
        by_cases s25740 : a<25740
        ·
          by_cases s25716 : a<25716
          ·
            exact List.all_eq_true.mp relieftagbinding25692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25764 : a<25764
          ·
            exact List.all_eq_true.mp relieftagbinding25740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25836 : a<25836
        ·
          by_cases s25812 : a<25812
          ·
            exact List.all_eq_true.mp relieftagbinding25788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25860 : a<25860
          ·
            exact List.all_eq_true.mp relieftagbinding25836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26076 : a<26076
    ·
      by_cases s25980 : a<25980
      ·
        by_cases s25932 : a<25932
        ·
          by_cases s25908 : a<25908
          ·
            exact List.all_eq_true.mp relieftagbinding25884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25956 : a<25956
          ·
            exact List.all_eq_true.mp relieftagbinding25932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26028 : a<26028
        ·
          by_cases s26004 : a<26004
          ·
            exact List.all_eq_true.mp relieftagbinding25980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26052 : a<26052
          ·
            exact List.all_eq_true.mp relieftagbinding26028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26172 : a<26172
      ·
        by_cases s26124 : a<26124
        ·
          by_cases s26100 : a<26100
          ·
            exact List.all_eq_true.mp relieftagbinding26076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26148 : a<26148
          ·
            exact List.all_eq_true.mp relieftagbinding26124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26220 : a<26220
        ·
          by_cases s26196 : a<26196
          ·
            exact List.all_eq_true.mp relieftagbinding26172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26244 : a<26244
          ·
            exact List.all_eq_true.mp relieftagbinding26220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding26244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
