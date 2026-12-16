module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding18000 : (List.range' 18000 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18024 : (List.range' 18024 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18048 : (List.range' 18048 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18072 : (List.range' 18072 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18096 : (List.range' 18096 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18120 : (List.range' 18120 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18144 : (List.range' 18144 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18168 : (List.range' 18168 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18192 : (List.range' 18192 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18216 : (List.range' 18216 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18240 : (List.range' 18240 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18264 : (List.range' 18264 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18288 : (List.range' 18288 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18312 : (List.range' 18312 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18336 : (List.range' 18336 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18360 : (List.range' 18360 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18384 : (List.range' 18384 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18408 : (List.range' 18408 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18432 : (List.range' 18432 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18456 : (List.range' 18456 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18480 : (List.range' 18480 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18504 : (List.range' 18504 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18528 : (List.range' 18528 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18552 : (List.range' 18552 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18576 : (List.range' 18576 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18600 : (List.range' 18600 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18624 : (List.range' 18624 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18648 : (List.range' 18648 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18672 : (List.range' 18672 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18696 : (List.range' 18696 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18720 : (List.range' 18720 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding18744 : (List.range' 18744 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding24 (a : Nat) (lo : 18000≤a) (hi : a<18750) : quickTagTest a=true := by
  by_cases s18384 : a<18384
  ·
    by_cases s18192 : a<18192
    ·
      by_cases s18096 : a<18096
      ·
        by_cases s18048 : a<18048
        ·
          by_cases s18024 : a<18024
          ·
            exact List.all_eq_true.mp relieftagbinding18000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18072 : a<18072
          ·
            exact List.all_eq_true.mp relieftagbinding18048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18144 : a<18144
        ·
          by_cases s18120 : a<18120
          ·
            exact List.all_eq_true.mp relieftagbinding18096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18168 : a<18168
          ·
            exact List.all_eq_true.mp relieftagbinding18144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18288 : a<18288
      ·
        by_cases s18240 : a<18240
        ·
          by_cases s18216 : a<18216
          ·
            exact List.all_eq_true.mp relieftagbinding18192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18264 : a<18264
          ·
            exact List.all_eq_true.mp relieftagbinding18240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18336 : a<18336
        ·
          by_cases s18312 : a<18312
          ·
            exact List.all_eq_true.mp relieftagbinding18288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18360 : a<18360
          ·
            exact List.all_eq_true.mp relieftagbinding18336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s18576 : a<18576
    ·
      by_cases s18480 : a<18480
      ·
        by_cases s18432 : a<18432
        ·
          by_cases s18408 : a<18408
          ·
            exact List.all_eq_true.mp relieftagbinding18384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18456 : a<18456
          ·
            exact List.all_eq_true.mp relieftagbinding18432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18528 : a<18528
        ·
          by_cases s18504 : a<18504
          ·
            exact List.all_eq_true.mp relieftagbinding18480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18552 : a<18552
          ·
            exact List.all_eq_true.mp relieftagbinding18528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18672 : a<18672
      ·
        by_cases s18624 : a<18624
        ·
          by_cases s18600 : a<18600
          ·
            exact List.all_eq_true.mp relieftagbinding18576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18648 : a<18648
          ·
            exact List.all_eq_true.mp relieftagbinding18624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18720 : a<18720
        ·
          by_cases s18696 : a<18696
          ·
            exact List.all_eq_true.mp relieftagbinding18672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18744 : a<18744
          ·
            exact List.all_eq_true.mp relieftagbinding18720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding18744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
