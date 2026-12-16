module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding4500 : (List.range' 4500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4524 : (List.range' 4524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4548 : (List.range' 4548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4572 : (List.range' 4572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4596 : (List.range' 4596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4620 : (List.range' 4620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4644 : (List.range' 4644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4668 : (List.range' 4668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4692 : (List.range' 4692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4716 : (List.range' 4716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4740 : (List.range' 4740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4764 : (List.range' 4764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4788 : (List.range' 4788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4812 : (List.range' 4812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4836 : (List.range' 4836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4860 : (List.range' 4860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4884 : (List.range' 4884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4908 : (List.range' 4908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4932 : (List.range' 4932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4956 : (List.range' 4956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding4980 : (List.range' 4980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5004 : (List.range' 5004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5028 : (List.range' 5028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5052 : (List.range' 5052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5076 : (List.range' 5076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5100 : (List.range' 5100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5124 : (List.range' 5124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5148 : (List.range' 5148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5172 : (List.range' 5172 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5196 : (List.range' 5196 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5220 : (List.range' 5220 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5244 : (List.range' 5244 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding6 (a : Nat) (lo : 4500≤a) (hi : a<5250) : quickTagTest a=true := by
  by_cases s4884 : a<4884
  ·
    by_cases s4692 : a<4692
    ·
      by_cases s4596 : a<4596
      ·
        by_cases s4548 : a<4548
        ·
          by_cases s4524 : a<4524
          ·
            exact List.all_eq_true.mp relieftagbinding4500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4572 : a<4572
          ·
            exact List.all_eq_true.mp relieftagbinding4548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4644 : a<4644
        ·
          by_cases s4620 : a<4620
          ·
            exact List.all_eq_true.mp relieftagbinding4596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4668 : a<4668
          ·
            exact List.all_eq_true.mp relieftagbinding4644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4788 : a<4788
      ·
        by_cases s4740 : a<4740
        ·
          by_cases s4716 : a<4716
          ·
            exact List.all_eq_true.mp relieftagbinding4692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4764 : a<4764
          ·
            exact List.all_eq_true.mp relieftagbinding4740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4836 : a<4836
        ·
          by_cases s4812 : a<4812
          ·
            exact List.all_eq_true.mp relieftagbinding4788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4860 : a<4860
          ·
            exact List.all_eq_true.mp relieftagbinding4836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5076 : a<5076
    ·
      by_cases s4980 : a<4980
      ·
        by_cases s4932 : a<4932
        ·
          by_cases s4908 : a<4908
          ·
            exact List.all_eq_true.mp relieftagbinding4884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4956 : a<4956
          ·
            exact List.all_eq_true.mp relieftagbinding4932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding4956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5028 : a<5028
        ·
          by_cases s5004 : a<5004
          ·
            exact List.all_eq_true.mp relieftagbinding4980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5052 : a<5052
          ·
            exact List.all_eq_true.mp relieftagbinding5028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5172 : a<5172
      ·
        by_cases s5124 : a<5124
        ·
          by_cases s5100 : a<5100
          ·
            exact List.all_eq_true.mp relieftagbinding5076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5148 : a<5148
          ·
            exact List.all_eq_true.mp relieftagbinding5124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5220 : a<5220
        ·
          by_cases s5196 : a<5196
          ·
            exact List.all_eq_true.mp relieftagbinding5172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5244 : a<5244
          ·
            exact List.all_eq_true.mp relieftagbinding5220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
