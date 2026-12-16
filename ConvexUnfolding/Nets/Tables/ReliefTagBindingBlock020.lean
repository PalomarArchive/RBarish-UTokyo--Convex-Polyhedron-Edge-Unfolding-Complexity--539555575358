module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding15000 : (List.range' 15000 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15024 : (List.range' 15024 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15048 : (List.range' 15048 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15072 : (List.range' 15072 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15096 : (List.range' 15096 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15120 : (List.range' 15120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15144 : (List.range' 15144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15168 : (List.range' 15168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15192 : (List.range' 15192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15216 : (List.range' 15216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15240 : (List.range' 15240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15264 : (List.range' 15264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15288 : (List.range' 15288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15312 : (List.range' 15312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15336 : (List.range' 15336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15360 : (List.range' 15360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15384 : (List.range' 15384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15408 : (List.range' 15408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15432 : (List.range' 15432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15456 : (List.range' 15456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15480 : (List.range' 15480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15504 : (List.range' 15504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15528 : (List.range' 15528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15552 : (List.range' 15552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15576 : (List.range' 15576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15600 : (List.range' 15600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15624 : (List.range' 15624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15648 : (List.range' 15648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15672 : (List.range' 15672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15696 : (List.range' 15696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15720 : (List.range' 15720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding15744 : (List.range' 15744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding20 (a : Nat) (lo : 15000≤a) (hi : a<15750) : quickTagTest a=true := by
  by_cases s15384 : a<15384
  ·
    by_cases s15192 : a<15192
    ·
      by_cases s15096 : a<15096
      ·
        by_cases s15048 : a<15048
        ·
          by_cases s15024 : a<15024
          ·
            exact List.all_eq_true.mp relieftagbinding15000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15072 : a<15072
          ·
            exact List.all_eq_true.mp relieftagbinding15048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15144 : a<15144
        ·
          by_cases s15120 : a<15120
          ·
            exact List.all_eq_true.mp relieftagbinding15096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15168 : a<15168
          ·
            exact List.all_eq_true.mp relieftagbinding15144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15288 : a<15288
      ·
        by_cases s15240 : a<15240
        ·
          by_cases s15216 : a<15216
          ·
            exact List.all_eq_true.mp relieftagbinding15192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15264 : a<15264
          ·
            exact List.all_eq_true.mp relieftagbinding15240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15336 : a<15336
        ·
          by_cases s15312 : a<15312
          ·
            exact List.all_eq_true.mp relieftagbinding15288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15360 : a<15360
          ·
            exact List.all_eq_true.mp relieftagbinding15336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s15576 : a<15576
    ·
      by_cases s15480 : a<15480
      ·
        by_cases s15432 : a<15432
        ·
          by_cases s15408 : a<15408
          ·
            exact List.all_eq_true.mp relieftagbinding15384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15456 : a<15456
          ·
            exact List.all_eq_true.mp relieftagbinding15432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15528 : a<15528
        ·
          by_cases s15504 : a<15504
          ·
            exact List.all_eq_true.mp relieftagbinding15480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15552 : a<15552
          ·
            exact List.all_eq_true.mp relieftagbinding15528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15672 : a<15672
      ·
        by_cases s15624 : a<15624
        ·
          by_cases s15600 : a<15600
          ·
            exact List.all_eq_true.mp relieftagbinding15576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15648 : a<15648
          ·
            exact List.all_eq_true.mp relieftagbinding15624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15720 : a<15720
        ·
          by_cases s15696 : a<15696
          ·
            exact List.all_eq_true.mp relieftagbinding15672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15744 : a<15744
          ·
            exact List.all_eq_true.mp relieftagbinding15720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding15744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
