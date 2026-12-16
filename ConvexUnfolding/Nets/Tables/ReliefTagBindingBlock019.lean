module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding14250 : (List.range' 14250 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14274 : (List.range' 14274 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14298 : (List.range' 14298 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14322 : (List.range' 14322 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14346 : (List.range' 14346 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14370 : (List.range' 14370 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14394 : (List.range' 14394 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14418 : (List.range' 14418 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14442 : (List.range' 14442 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14466 : (List.range' 14466 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14490 : (List.range' 14490 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14514 : (List.range' 14514 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14538 : (List.range' 14538 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14562 : (List.range' 14562 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14586 : (List.range' 14586 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14610 : (List.range' 14610 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14634 : (List.range' 14634 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14658 : (List.range' 14658 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14682 : (List.range' 14682 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14706 : (List.range' 14706 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14730 : (List.range' 14730 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14754 : (List.range' 14754 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14778 : (List.range' 14778 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14802 : (List.range' 14802 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14826 : (List.range' 14826 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14850 : (List.range' 14850 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14874 : (List.range' 14874 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14898 : (List.range' 14898 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14922 : (List.range' 14922 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14946 : (List.range' 14946 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14970 : (List.range' 14970 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding14994 : (List.range' 14994 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding19 (a : Nat) (lo : 14250≤a) (hi : a<15000) : quickTagTest a=true := by
  by_cases s14634 : a<14634
  ·
    by_cases s14442 : a<14442
    ·
      by_cases s14346 : a<14346
      ·
        by_cases s14298 : a<14298
        ·
          by_cases s14274 : a<14274
          ·
            exact List.all_eq_true.mp relieftagbinding14250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14322 : a<14322
          ·
            exact List.all_eq_true.mp relieftagbinding14298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14394 : a<14394
        ·
          by_cases s14370 : a<14370
          ·
            exact List.all_eq_true.mp relieftagbinding14346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14418 : a<14418
          ·
            exact List.all_eq_true.mp relieftagbinding14394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14538 : a<14538
      ·
        by_cases s14490 : a<14490
        ·
          by_cases s14466 : a<14466
          ·
            exact List.all_eq_true.mp relieftagbinding14442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14514 : a<14514
          ·
            exact List.all_eq_true.mp relieftagbinding14490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14586 : a<14586
        ·
          by_cases s14562 : a<14562
          ·
            exact List.all_eq_true.mp relieftagbinding14538 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14562 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14610 : a<14610
          ·
            exact List.all_eq_true.mp relieftagbinding14586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14826 : a<14826
    ·
      by_cases s14730 : a<14730
      ·
        by_cases s14682 : a<14682
        ·
          by_cases s14658 : a<14658
          ·
            exact List.all_eq_true.mp relieftagbinding14634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14706 : a<14706
          ·
            exact List.all_eq_true.mp relieftagbinding14682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14778 : a<14778
        ·
          by_cases s14754 : a<14754
          ·
            exact List.all_eq_true.mp relieftagbinding14730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14754 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14802 : a<14802
          ·
            exact List.all_eq_true.mp relieftagbinding14778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14922 : a<14922
      ·
        by_cases s14874 : a<14874
        ·
          by_cases s14850 : a<14850
          ·
            exact List.all_eq_true.mp relieftagbinding14826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14898 : a<14898
          ·
            exact List.all_eq_true.mp relieftagbinding14874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14898 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14970 : a<14970
        ·
          by_cases s14946 : a<14946
          ·
            exact List.all_eq_true.mp relieftagbinding14922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14994 : a<14994
          ·
            exact List.all_eq_true.mp relieftagbinding14970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding14994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
