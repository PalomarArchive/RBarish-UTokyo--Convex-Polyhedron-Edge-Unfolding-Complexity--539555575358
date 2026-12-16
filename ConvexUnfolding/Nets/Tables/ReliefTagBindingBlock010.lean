module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding7500 : (List.range' 7500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7524 : (List.range' 7524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7548 : (List.range' 7548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7572 : (List.range' 7572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7596 : (List.range' 7596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7620 : (List.range' 7620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7644 : (List.range' 7644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7668 : (List.range' 7668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7692 : (List.range' 7692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7716 : (List.range' 7716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7740 : (List.range' 7740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7764 : (List.range' 7764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7788 : (List.range' 7788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7812 : (List.range' 7812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7836 : (List.range' 7836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7860 : (List.range' 7860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7884 : (List.range' 7884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7908 : (List.range' 7908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7932 : (List.range' 7932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7956 : (List.range' 7956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7980 : (List.range' 7980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8004 : (List.range' 8004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8028 : (List.range' 8028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8052 : (List.range' 8052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8076 : (List.range' 8076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8100 : (List.range' 8100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8124 : (List.range' 8124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8148 : (List.range' 8148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8172 : (List.range' 8172 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8196 : (List.range' 8196 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8220 : (List.range' 8220 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8244 : (List.range' 8244 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding10 (a : Nat) (lo : 7500≤a) (hi : a<8250) : quickTagTest a=true := by
  by_cases s7884 : a<7884
  ·
    by_cases s7692 : a<7692
    ·
      by_cases s7596 : a<7596
      ·
        by_cases s7548 : a<7548
        ·
          by_cases s7524 : a<7524
          ·
            exact List.all_eq_true.mp relieftagbinding7500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7572 : a<7572
          ·
            exact List.all_eq_true.mp relieftagbinding7548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7644 : a<7644
        ·
          by_cases s7620 : a<7620
          ·
            exact List.all_eq_true.mp relieftagbinding7596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7668 : a<7668
          ·
            exact List.all_eq_true.mp relieftagbinding7644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7788 : a<7788
      ·
        by_cases s7740 : a<7740
        ·
          by_cases s7716 : a<7716
          ·
            exact List.all_eq_true.mp relieftagbinding7692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7764 : a<7764
          ·
            exact List.all_eq_true.mp relieftagbinding7740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7836 : a<7836
        ·
          by_cases s7812 : a<7812
          ·
            exact List.all_eq_true.mp relieftagbinding7788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7860 : a<7860
          ·
            exact List.all_eq_true.mp relieftagbinding7836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8076 : a<8076
    ·
      by_cases s7980 : a<7980
      ·
        by_cases s7932 : a<7932
        ·
          by_cases s7908 : a<7908
          ·
            exact List.all_eq_true.mp relieftagbinding7884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7956 : a<7956
          ·
            exact List.all_eq_true.mp relieftagbinding7932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8028 : a<8028
        ·
          by_cases s8004 : a<8004
          ·
            exact List.all_eq_true.mp relieftagbinding7980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8052 : a<8052
          ·
            exact List.all_eq_true.mp relieftagbinding8028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8172 : a<8172
      ·
        by_cases s8124 : a<8124
        ·
          by_cases s8100 : a<8100
          ·
            exact List.all_eq_true.mp relieftagbinding8076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8148 : a<8148
          ·
            exact List.all_eq_true.mp relieftagbinding8124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8220 : a<8220
        ·
          by_cases s8196 : a<8196
          ·
            exact List.all_eq_true.mp relieftagbinding8172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8244 : a<8244
          ·
            exact List.all_eq_true.mp relieftagbinding8220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
