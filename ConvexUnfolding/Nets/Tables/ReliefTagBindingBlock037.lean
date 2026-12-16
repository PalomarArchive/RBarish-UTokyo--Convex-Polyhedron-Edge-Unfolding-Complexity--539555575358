module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding27750 : (List.range' 27750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27774 : (List.range' 27774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27798 : (List.range' 27798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27822 : (List.range' 27822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27846 : (List.range' 27846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27870 : (List.range' 27870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27894 : (List.range' 27894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27918 : (List.range' 27918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27942 : (List.range' 27942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27966 : (List.range' 27966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding27990 : (List.range' 27990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28014 : (List.range' 28014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28038 : (List.range' 28038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28062 : (List.range' 28062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28086 : (List.range' 28086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28110 : (List.range' 28110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28134 : (List.range' 28134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28158 : (List.range' 28158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28182 : (List.range' 28182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28206 : (List.range' 28206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28230 : (List.range' 28230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28254 : (List.range' 28254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28278 : (List.range' 28278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28302 : (List.range' 28302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28326 : (List.range' 28326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28350 : (List.range' 28350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28374 : (List.range' 28374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28398 : (List.range' 28398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28422 : (List.range' 28422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28446 : (List.range' 28446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28470 : (List.range' 28470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding28494 : (List.range' 28494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding37 (a : Nat) (lo : 27750≤a) (hi : a<28500) : quickTagTest a=true := by
  by_cases s28134 : a<28134
  ·
    by_cases s27942 : a<27942
    ·
      by_cases s27846 : a<27846
      ·
        by_cases s27798 : a<27798
        ·
          by_cases s27774 : a<27774
          ·
            exact List.all_eq_true.mp relieftagbinding27750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27822 : a<27822
          ·
            exact List.all_eq_true.mp relieftagbinding27798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27894 : a<27894
        ·
          by_cases s27870 : a<27870
          ·
            exact List.all_eq_true.mp relieftagbinding27846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27918 : a<27918
          ·
            exact List.all_eq_true.mp relieftagbinding27894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28038 : a<28038
      ·
        by_cases s27990 : a<27990
        ·
          by_cases s27966 : a<27966
          ·
            exact List.all_eq_true.mp relieftagbinding27942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding27966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28014 : a<28014
          ·
            exact List.all_eq_true.mp relieftagbinding27990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28086 : a<28086
        ·
          by_cases s28062 : a<28062
          ·
            exact List.all_eq_true.mp relieftagbinding28038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28110 : a<28110
          ·
            exact List.all_eq_true.mp relieftagbinding28086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s28326 : a<28326
    ·
      by_cases s28230 : a<28230
      ·
        by_cases s28182 : a<28182
        ·
          by_cases s28158 : a<28158
          ·
            exact List.all_eq_true.mp relieftagbinding28134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28206 : a<28206
          ·
            exact List.all_eq_true.mp relieftagbinding28182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28278 : a<28278
        ·
          by_cases s28254 : a<28254
          ·
            exact List.all_eq_true.mp relieftagbinding28230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28302 : a<28302
          ·
            exact List.all_eq_true.mp relieftagbinding28278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28422 : a<28422
      ·
        by_cases s28374 : a<28374
        ·
          by_cases s28350 : a<28350
          ·
            exact List.all_eq_true.mp relieftagbinding28326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28398 : a<28398
          ·
            exact List.all_eq_true.mp relieftagbinding28374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28470 : a<28470
        ·
          by_cases s28446 : a<28446
          ·
            exact List.all_eq_true.mp relieftagbinding28422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28494 : a<28494
          ·
            exact List.all_eq_true.mp relieftagbinding28470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding28494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
