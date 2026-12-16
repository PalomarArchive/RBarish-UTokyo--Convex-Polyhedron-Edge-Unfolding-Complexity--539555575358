module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding12000 : (List.range' 12000 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12024 : (List.range' 12024 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12048 : (List.range' 12048 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12072 : (List.range' 12072 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12096 : (List.range' 12096 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12120 : (List.range' 12120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12144 : (List.range' 12144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12168 : (List.range' 12168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12192 : (List.range' 12192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12216 : (List.range' 12216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12240 : (List.range' 12240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12264 : (List.range' 12264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12288 : (List.range' 12288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12312 : (List.range' 12312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12336 : (List.range' 12336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12360 : (List.range' 12360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12384 : (List.range' 12384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12408 : (List.range' 12408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12432 : (List.range' 12432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12456 : (List.range' 12456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12480 : (List.range' 12480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12504 : (List.range' 12504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12528 : (List.range' 12528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12552 : (List.range' 12552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12576 : (List.range' 12576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12600 : (List.range' 12600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12624 : (List.range' 12624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12648 : (List.range' 12648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12672 : (List.range' 12672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12696 : (List.range' 12696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12720 : (List.range' 12720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12744 : (List.range' 12744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding16 (a : Nat) (lo : 12000≤a) (hi : a<12750) : quickTagTest a=true := by
  by_cases s12384 : a<12384
  ·
    by_cases s12192 : a<12192
    ·
      by_cases s12096 : a<12096
      ·
        by_cases s12048 : a<12048
        ·
          by_cases s12024 : a<12024
          ·
            exact List.all_eq_true.mp relieftagbinding12000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12072 : a<12072
          ·
            exact List.all_eq_true.mp relieftagbinding12048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12144 : a<12144
        ·
          by_cases s12120 : a<12120
          ·
            exact List.all_eq_true.mp relieftagbinding12096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12168 : a<12168
          ·
            exact List.all_eq_true.mp relieftagbinding12144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s12288 : a<12288
      ·
        by_cases s12240 : a<12240
        ·
          by_cases s12216 : a<12216
          ·
            exact List.all_eq_true.mp relieftagbinding12192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12264 : a<12264
          ·
            exact List.all_eq_true.mp relieftagbinding12240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12336 : a<12336
        ·
          by_cases s12312 : a<12312
          ·
            exact List.all_eq_true.mp relieftagbinding12288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12360 : a<12360
          ·
            exact List.all_eq_true.mp relieftagbinding12336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s12576 : a<12576
    ·
      by_cases s12480 : a<12480
      ·
        by_cases s12432 : a<12432
        ·
          by_cases s12408 : a<12408
          ·
            exact List.all_eq_true.mp relieftagbinding12384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12456 : a<12456
          ·
            exact List.all_eq_true.mp relieftagbinding12432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12528 : a<12528
        ·
          by_cases s12504 : a<12504
          ·
            exact List.all_eq_true.mp relieftagbinding12480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12552 : a<12552
          ·
            exact List.all_eq_true.mp relieftagbinding12528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s12672 : a<12672
      ·
        by_cases s12624 : a<12624
        ·
          by_cases s12600 : a<12600
          ·
            exact List.all_eq_true.mp relieftagbinding12576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12648 : a<12648
          ·
            exact List.all_eq_true.mp relieftagbinding12624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12720 : a<12720
        ·
          by_cases s12696 : a<12696
          ·
            exact List.all_eq_true.mp relieftagbinding12672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12744 : a<12744
          ·
            exact List.all_eq_true.mp relieftagbinding12720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
