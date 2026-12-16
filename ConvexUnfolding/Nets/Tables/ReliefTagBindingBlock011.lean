module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding8250 : (List.range' 8250 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8274 : (List.range' 8274 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8298 : (List.range' 8298 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8322 : (List.range' 8322 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8346 : (List.range' 8346 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8370 : (List.range' 8370 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8394 : (List.range' 8394 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8418 : (List.range' 8418 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8442 : (List.range' 8442 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8466 : (List.range' 8466 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8490 : (List.range' 8490 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8514 : (List.range' 8514 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8538 : (List.range' 8538 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8562 : (List.range' 8562 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8586 : (List.range' 8586 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8610 : (List.range' 8610 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8634 : (List.range' 8634 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8658 : (List.range' 8658 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8682 : (List.range' 8682 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8706 : (List.range' 8706 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8730 : (List.range' 8730 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8754 : (List.range' 8754 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8778 : (List.range' 8778 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8802 : (List.range' 8802 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8826 : (List.range' 8826 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8850 : (List.range' 8850 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8874 : (List.range' 8874 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8898 : (List.range' 8898 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8922 : (List.range' 8922 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8946 : (List.range' 8946 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8970 : (List.range' 8970 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding8994 : (List.range' 8994 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding11 (a : Nat) (lo : 8250≤a) (hi : a<9000) : quickTagTest a=true := by
  by_cases s8634 : a<8634
  ·
    by_cases s8442 : a<8442
    ·
      by_cases s8346 : a<8346
      ·
        by_cases s8298 : a<8298
        ·
          by_cases s8274 : a<8274
          ·
            exact List.all_eq_true.mp relieftagbinding8250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8322 : a<8322
          ·
            exact List.all_eq_true.mp relieftagbinding8298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8394 : a<8394
        ·
          by_cases s8370 : a<8370
          ·
            exact List.all_eq_true.mp relieftagbinding8346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8418 : a<8418
          ·
            exact List.all_eq_true.mp relieftagbinding8394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8538 : a<8538
      ·
        by_cases s8490 : a<8490
        ·
          by_cases s8466 : a<8466
          ·
            exact List.all_eq_true.mp relieftagbinding8442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8514 : a<8514
          ·
            exact List.all_eq_true.mp relieftagbinding8490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8586 : a<8586
        ·
          by_cases s8562 : a<8562
          ·
            exact List.all_eq_true.mp relieftagbinding8538 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8562 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8610 : a<8610
          ·
            exact List.all_eq_true.mp relieftagbinding8586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8826 : a<8826
    ·
      by_cases s8730 : a<8730
      ·
        by_cases s8682 : a<8682
        ·
          by_cases s8658 : a<8658
          ·
            exact List.all_eq_true.mp relieftagbinding8634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8706 : a<8706
          ·
            exact List.all_eq_true.mp relieftagbinding8682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8778 : a<8778
        ·
          by_cases s8754 : a<8754
          ·
            exact List.all_eq_true.mp relieftagbinding8730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8754 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8802 : a<8802
          ·
            exact List.all_eq_true.mp relieftagbinding8778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8922 : a<8922
      ·
        by_cases s8874 : a<8874
        ·
          by_cases s8850 : a<8850
          ·
            exact List.all_eq_true.mp relieftagbinding8826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8898 : a<8898
          ·
            exact List.all_eq_true.mp relieftagbinding8874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8898 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8970 : a<8970
        ·
          by_cases s8946 : a<8946
          ·
            exact List.all_eq_true.mp relieftagbinding8922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8994 : a<8994
          ·
            exact List.all_eq_true.mp relieftagbinding8970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding8994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
