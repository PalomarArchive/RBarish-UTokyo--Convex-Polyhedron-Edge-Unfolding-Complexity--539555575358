module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding5250 : (List.range' 5250 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5274 : (List.range' 5274 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5298 : (List.range' 5298 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5322 : (List.range' 5322 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5346 : (List.range' 5346 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5370 : (List.range' 5370 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5394 : (List.range' 5394 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5418 : (List.range' 5418 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5442 : (List.range' 5442 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5466 : (List.range' 5466 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5490 : (List.range' 5490 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5514 : (List.range' 5514 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5538 : (List.range' 5538 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5562 : (List.range' 5562 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5586 : (List.range' 5586 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5610 : (List.range' 5610 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5634 : (List.range' 5634 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5658 : (List.range' 5658 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5682 : (List.range' 5682 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5706 : (List.range' 5706 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5730 : (List.range' 5730 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5754 : (List.range' 5754 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5778 : (List.range' 5778 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5802 : (List.range' 5802 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5826 : (List.range' 5826 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5850 : (List.range' 5850 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5874 : (List.range' 5874 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5898 : (List.range' 5898 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5922 : (List.range' 5922 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5946 : (List.range' 5946 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5970 : (List.range' 5970 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding5994 : (List.range' 5994 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding7 (a : Nat) (lo : 5250≤a) (hi : a<6000) : quickTagTest a=true := by
  by_cases s5634 : a<5634
  ·
    by_cases s5442 : a<5442
    ·
      by_cases s5346 : a<5346
      ·
        by_cases s5298 : a<5298
        ·
          by_cases s5274 : a<5274
          ·
            exact List.all_eq_true.mp relieftagbinding5250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5322 : a<5322
          ·
            exact List.all_eq_true.mp relieftagbinding5298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5394 : a<5394
        ·
          by_cases s5370 : a<5370
          ·
            exact List.all_eq_true.mp relieftagbinding5346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5418 : a<5418
          ·
            exact List.all_eq_true.mp relieftagbinding5394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5538 : a<5538
      ·
        by_cases s5490 : a<5490
        ·
          by_cases s5466 : a<5466
          ·
            exact List.all_eq_true.mp relieftagbinding5442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5514 : a<5514
          ·
            exact List.all_eq_true.mp relieftagbinding5490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5586 : a<5586
        ·
          by_cases s5562 : a<5562
          ·
            exact List.all_eq_true.mp relieftagbinding5538 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5562 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5610 : a<5610
          ·
            exact List.all_eq_true.mp relieftagbinding5586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5826 : a<5826
    ·
      by_cases s5730 : a<5730
      ·
        by_cases s5682 : a<5682
        ·
          by_cases s5658 : a<5658
          ·
            exact List.all_eq_true.mp relieftagbinding5634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5706 : a<5706
          ·
            exact List.all_eq_true.mp relieftagbinding5682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5778 : a<5778
        ·
          by_cases s5754 : a<5754
          ·
            exact List.all_eq_true.mp relieftagbinding5730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5754 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5802 : a<5802
          ·
            exact List.all_eq_true.mp relieftagbinding5778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5922 : a<5922
      ·
        by_cases s5874 : a<5874
        ·
          by_cases s5850 : a<5850
          ·
            exact List.all_eq_true.mp relieftagbinding5826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5898 : a<5898
          ·
            exact List.all_eq_true.mp relieftagbinding5874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5898 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5970 : a<5970
        ·
          by_cases s5946 : a<5946
          ·
            exact List.all_eq_true.mp relieftagbinding5922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5994 : a<5994
          ·
            exact List.all_eq_true.mp relieftagbinding5970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding5994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
