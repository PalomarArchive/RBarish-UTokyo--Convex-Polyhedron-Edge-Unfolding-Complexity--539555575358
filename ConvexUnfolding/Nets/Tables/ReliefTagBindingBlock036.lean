module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding27000 : (List.range' 27000 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27024 : (List.range' 27024 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27048 : (List.range' 27048 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27072 : (List.range' 27072 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27096 : (List.range' 27096 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27120 : (List.range' 27120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27144 : (List.range' 27144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27168 : (List.range' 27168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27192 : (List.range' 27192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27216 : (List.range' 27216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27240 : (List.range' 27240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27264 : (List.range' 27264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27288 : (List.range' 27288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27312 : (List.range' 27312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27336 : (List.range' 27336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27360 : (List.range' 27360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27384 : (List.range' 27384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27408 : (List.range' 27408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27432 : (List.range' 27432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27456 : (List.range' 27456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27480 : (List.range' 27480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27504 : (List.range' 27504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27528 : (List.range' 27528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27552 : (List.range' 27552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27576 : (List.range' 27576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27600 : (List.range' 27600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27624 : (List.range' 27624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27648 : (List.range' 27648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27672 : (List.range' 27672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27696 : (List.range' 27696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27720 : (List.range' 27720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27744 : (List.range' 27744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding36 (a : Nat) (lo : 27000≤a) (hi : a<27750) : quickTagTest a=true := by
  by_cases s27384 : a<27384
  ·
    by_cases s27192 : a<27192
    ·
      by_cases s27096 : a<27096
      ·
        by_cases s27048 : a<27048
        ·
          by_cases s27024 : a<27024
          ·
            exact List.all_eq_true.mp relieftagbinding27000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27072 : a<27072
          ·
            exact List.all_eq_true.mp relieftagbinding27048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27144 : a<27144
        ·
          by_cases s27120 : a<27120
          ·
            exact List.all_eq_true.mp relieftagbinding27096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27168 : a<27168
          ·
            exact List.all_eq_true.mp relieftagbinding27144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s27288 : a<27288
      ·
        by_cases s27240 : a<27240
        ·
          by_cases s27216 : a<27216
          ·
            exact List.all_eq_true.mp relieftagbinding27192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27264 : a<27264
          ·
            exact List.all_eq_true.mp relieftagbinding27240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27336 : a<27336
        ·
          by_cases s27312 : a<27312
          ·
            exact List.all_eq_true.mp relieftagbinding27288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27360 : a<27360
          ·
            exact List.all_eq_true.mp relieftagbinding27336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s27576 : a<27576
    ·
      by_cases s27480 : a<27480
      ·
        by_cases s27432 : a<27432
        ·
          by_cases s27408 : a<27408
          ·
            exact List.all_eq_true.mp relieftagbinding27384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27456 : a<27456
          ·
            exact List.all_eq_true.mp relieftagbinding27432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27528 : a<27528
        ·
          by_cases s27504 : a<27504
          ·
            exact List.all_eq_true.mp relieftagbinding27480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27552 : a<27552
          ·
            exact List.all_eq_true.mp relieftagbinding27528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s27672 : a<27672
      ·
        by_cases s27624 : a<27624
        ·
          by_cases s27600 : a<27600
          ·
            exact List.all_eq_true.mp relieftagbinding27576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27648 : a<27648
          ·
            exact List.all_eq_true.mp relieftagbinding27624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27720 : a<27720
        ·
          by_cases s27696 : a<27696
          ·
            exact List.all_eq_true.mp relieftagbinding27672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27744 : a<27744
          ·
            exact List.all_eq_true.mp relieftagbinding27720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
