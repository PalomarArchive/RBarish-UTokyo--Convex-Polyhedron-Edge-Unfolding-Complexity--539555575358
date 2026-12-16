module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding19500 : (List.range' 19500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19524 : (List.range' 19524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19548 : (List.range' 19548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19572 : (List.range' 19572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19596 : (List.range' 19596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19620 : (List.range' 19620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19644 : (List.range' 19644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19668 : (List.range' 19668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19692 : (List.range' 19692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19716 : (List.range' 19716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19740 : (List.range' 19740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19764 : (List.range' 19764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19788 : (List.range' 19788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19812 : (List.range' 19812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19836 : (List.range' 19836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19860 : (List.range' 19860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19884 : (List.range' 19884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19908 : (List.range' 19908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19932 : (List.range' 19932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19956 : (List.range' 19956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding19980 : (List.range' 19980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20004 : (List.range' 20004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20028 : (List.range' 20028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20052 : (List.range' 20052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20076 : (List.range' 20076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20100 : (List.range' 20100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20124 : (List.range' 20124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20148 : (List.range' 20148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20172 : (List.range' 20172 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20196 : (List.range' 20196 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20220 : (List.range' 20220 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding20244 : (List.range' 20244 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding26 (a : Nat) (lo : 19500≤a) (hi : a<20250) : quickTagTest a=true := by
  by_cases s19884 : a<19884
  ·
    by_cases s19692 : a<19692
    ·
      by_cases s19596 : a<19596
      ·
        by_cases s19548 : a<19548
        ·
          by_cases s19524 : a<19524
          ·
            exact List.all_eq_true.mp relieftagbinding19500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19572 : a<19572
          ·
            exact List.all_eq_true.mp relieftagbinding19548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19644 : a<19644
        ·
          by_cases s19620 : a<19620
          ·
            exact List.all_eq_true.mp relieftagbinding19596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19668 : a<19668
          ·
            exact List.all_eq_true.mp relieftagbinding19644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19788 : a<19788
      ·
        by_cases s19740 : a<19740
        ·
          by_cases s19716 : a<19716
          ·
            exact List.all_eq_true.mp relieftagbinding19692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19764 : a<19764
          ·
            exact List.all_eq_true.mp relieftagbinding19740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19836 : a<19836
        ·
          by_cases s19812 : a<19812
          ·
            exact List.all_eq_true.mp relieftagbinding19788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19860 : a<19860
          ·
            exact List.all_eq_true.mp relieftagbinding19836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s20076 : a<20076
    ·
      by_cases s19980 : a<19980
      ·
        by_cases s19932 : a<19932
        ·
          by_cases s19908 : a<19908
          ·
            exact List.all_eq_true.mp relieftagbinding19884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19956 : a<19956
          ·
            exact List.all_eq_true.mp relieftagbinding19932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding19956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20028 : a<20028
        ·
          by_cases s20004 : a<20004
          ·
            exact List.all_eq_true.mp relieftagbinding19980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20052 : a<20052
          ·
            exact List.all_eq_true.mp relieftagbinding20028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20172 : a<20172
      ·
        by_cases s20124 : a<20124
        ·
          by_cases s20100 : a<20100
          ·
            exact List.all_eq_true.mp relieftagbinding20076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20148 : a<20148
          ·
            exact List.all_eq_true.mp relieftagbinding20124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20220 : a<20220
        ·
          by_cases s20196 : a<20196
          ·
            exact List.all_eq_true.mp relieftagbinding20172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20244 : a<20244
          ·
            exact List.all_eq_true.mp relieftagbinding20220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding20244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
