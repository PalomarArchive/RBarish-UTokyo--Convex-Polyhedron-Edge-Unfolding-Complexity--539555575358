module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding9000 : (List.range' 9000 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9024 : (List.range' 9024 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9048 : (List.range' 9048 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9072 : (List.range' 9072 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9096 : (List.range' 9096 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9120 : (List.range' 9120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9144 : (List.range' 9144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9168 : (List.range' 9168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9192 : (List.range' 9192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9216 : (List.range' 9216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9240 : (List.range' 9240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9264 : (List.range' 9264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9288 : (List.range' 9288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9312 : (List.range' 9312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9336 : (List.range' 9336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9360 : (List.range' 9360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9384 : (List.range' 9384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9408 : (List.range' 9408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9432 : (List.range' 9432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9456 : (List.range' 9456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9480 : (List.range' 9480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9504 : (List.range' 9504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9528 : (List.range' 9528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9552 : (List.range' 9552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9576 : (List.range' 9576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9600 : (List.range' 9600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9624 : (List.range' 9624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9648 : (List.range' 9648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9672 : (List.range' 9672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9696 : (List.range' 9696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9720 : (List.range' 9720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9744 : (List.range' 9744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding12 (a : Nat) (lo : 9000≤a) (hi : a<9750) : quickTagTest a=true := by
  by_cases s9384 : a<9384
  ·
    by_cases s9192 : a<9192
    ·
      by_cases s9096 : a<9096
      ·
        by_cases s9048 : a<9048
        ·
          by_cases s9024 : a<9024
          ·
            exact List.all_eq_true.mp relieftagbinding9000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9072 : a<9072
          ·
            exact List.all_eq_true.mp relieftagbinding9048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9144 : a<9144
        ·
          by_cases s9120 : a<9120
          ·
            exact List.all_eq_true.mp relieftagbinding9096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9168 : a<9168
          ·
            exact List.all_eq_true.mp relieftagbinding9144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s9288 : a<9288
      ·
        by_cases s9240 : a<9240
        ·
          by_cases s9216 : a<9216
          ·
            exact List.all_eq_true.mp relieftagbinding9192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9264 : a<9264
          ·
            exact List.all_eq_true.mp relieftagbinding9240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9336 : a<9336
        ·
          by_cases s9312 : a<9312
          ·
            exact List.all_eq_true.mp relieftagbinding9288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9360 : a<9360
          ·
            exact List.all_eq_true.mp relieftagbinding9336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s9576 : a<9576
    ·
      by_cases s9480 : a<9480
      ·
        by_cases s9432 : a<9432
        ·
          by_cases s9408 : a<9408
          ·
            exact List.all_eq_true.mp relieftagbinding9384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9456 : a<9456
          ·
            exact List.all_eq_true.mp relieftagbinding9432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9528 : a<9528
        ·
          by_cases s9504 : a<9504
          ·
            exact List.all_eq_true.mp relieftagbinding9480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9552 : a<9552
          ·
            exact List.all_eq_true.mp relieftagbinding9528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s9672 : a<9672
      ·
        by_cases s9624 : a<9624
        ·
          by_cases s9600 : a<9600
          ·
            exact List.all_eq_true.mp relieftagbinding9576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9648 : a<9648
          ·
            exact List.all_eq_true.mp relieftagbinding9624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9720 : a<9720
        ·
          by_cases s9696 : a<9696
          ·
            exact List.all_eq_true.mp relieftagbinding9672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9744 : a<9744
          ·
            exact List.all_eq_true.mp relieftagbinding9720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
