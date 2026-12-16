module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding24750 : (List.range' 24750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24774 : (List.range' 24774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24798 : (List.range' 24798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24822 : (List.range' 24822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24846 : (List.range' 24846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24870 : (List.range' 24870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24894 : (List.range' 24894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24918 : (List.range' 24918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24942 : (List.range' 24942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24966 : (List.range' 24966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding24990 : (List.range' 24990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25014 : (List.range' 25014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25038 : (List.range' 25038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25062 : (List.range' 25062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25086 : (List.range' 25086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25110 : (List.range' 25110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25134 : (List.range' 25134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25158 : (List.range' 25158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25182 : (List.range' 25182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25206 : (List.range' 25206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25230 : (List.range' 25230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25254 : (List.range' 25254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25278 : (List.range' 25278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25302 : (List.range' 25302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25326 : (List.range' 25326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25350 : (List.range' 25350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25374 : (List.range' 25374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25398 : (List.range' 25398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25422 : (List.range' 25422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25446 : (List.range' 25446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25470 : (List.range' 25470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding25494 : (List.range' 25494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding33 (a : Nat) (lo : 24750≤a) (hi : a<25500) : quickTagTest a=true := by
  by_cases s25134 : a<25134
  ·
    by_cases s24942 : a<24942
    ·
      by_cases s24846 : a<24846
      ·
        by_cases s24798 : a<24798
        ·
          by_cases s24774 : a<24774
          ·
            exact List.all_eq_true.mp relieftagbinding24750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24822 : a<24822
          ·
            exact List.all_eq_true.mp relieftagbinding24798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24894 : a<24894
        ·
          by_cases s24870 : a<24870
          ·
            exact List.all_eq_true.mp relieftagbinding24846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24918 : a<24918
          ·
            exact List.all_eq_true.mp relieftagbinding24894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25038 : a<25038
      ·
        by_cases s24990 : a<24990
        ·
          by_cases s24966 : a<24966
          ·
            exact List.all_eq_true.mp relieftagbinding24942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding24966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25014 : a<25014
          ·
            exact List.all_eq_true.mp relieftagbinding24990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25086 : a<25086
        ·
          by_cases s25062 : a<25062
          ·
            exact List.all_eq_true.mp relieftagbinding25038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25110 : a<25110
          ·
            exact List.all_eq_true.mp relieftagbinding25086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25326 : a<25326
    ·
      by_cases s25230 : a<25230
      ·
        by_cases s25182 : a<25182
        ·
          by_cases s25158 : a<25158
          ·
            exact List.all_eq_true.mp relieftagbinding25134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25206 : a<25206
          ·
            exact List.all_eq_true.mp relieftagbinding25182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25278 : a<25278
        ·
          by_cases s25254 : a<25254
          ·
            exact List.all_eq_true.mp relieftagbinding25230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25302 : a<25302
          ·
            exact List.all_eq_true.mp relieftagbinding25278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25422 : a<25422
      ·
        by_cases s25374 : a<25374
        ·
          by_cases s25350 : a<25350
          ·
            exact List.all_eq_true.mp relieftagbinding25326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25398 : a<25398
          ·
            exact List.all_eq_true.mp relieftagbinding25374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25470 : a<25470
        ·
          by_cases s25446 : a<25446
          ·
            exact List.all_eq_true.mp relieftagbinding25422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25494 : a<25494
          ·
            exact List.all_eq_true.mp relieftagbinding25470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding25494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
