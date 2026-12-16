module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding10500 : (List.range' 10500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10524 : (List.range' 10524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10548 : (List.range' 10548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10572 : (List.range' 10572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10596 : (List.range' 10596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10620 : (List.range' 10620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10644 : (List.range' 10644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10668 : (List.range' 10668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10692 : (List.range' 10692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10716 : (List.range' 10716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10740 : (List.range' 10740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10764 : (List.range' 10764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10788 : (List.range' 10788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10812 : (List.range' 10812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10836 : (List.range' 10836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10860 : (List.range' 10860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10884 : (List.range' 10884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10908 : (List.range' 10908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10932 : (List.range' 10932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10956 : (List.range' 10956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10980 : (List.range' 10980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11004 : (List.range' 11004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11028 : (List.range' 11028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11052 : (List.range' 11052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11076 : (List.range' 11076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11100 : (List.range' 11100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11124 : (List.range' 11124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11148 : (List.range' 11148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11172 : (List.range' 11172 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11196 : (List.range' 11196 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11220 : (List.range' 11220 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding11244 : (List.range' 11244 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding14 (a : Nat) (lo : 10500≤a) (hi : a<11250) : quickTagTest a=true := by
  by_cases s10884 : a<10884
  ·
    by_cases s10692 : a<10692
    ·
      by_cases s10596 : a<10596
      ·
        by_cases s10548 : a<10548
        ·
          by_cases s10524 : a<10524
          ·
            exact List.all_eq_true.mp relieftagbinding10500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10572 : a<10572
          ·
            exact List.all_eq_true.mp relieftagbinding10548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10644 : a<10644
        ·
          by_cases s10620 : a<10620
          ·
            exact List.all_eq_true.mp relieftagbinding10596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10668 : a<10668
          ·
            exact List.all_eq_true.mp relieftagbinding10644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s10788 : a<10788
      ·
        by_cases s10740 : a<10740
        ·
          by_cases s10716 : a<10716
          ·
            exact List.all_eq_true.mp relieftagbinding10692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10764 : a<10764
          ·
            exact List.all_eq_true.mp relieftagbinding10740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10836 : a<10836
        ·
          by_cases s10812 : a<10812
          ·
            exact List.all_eq_true.mp relieftagbinding10788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10860 : a<10860
          ·
            exact List.all_eq_true.mp relieftagbinding10836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s11076 : a<11076
    ·
      by_cases s10980 : a<10980
      ·
        by_cases s10932 : a<10932
        ·
          by_cases s10908 : a<10908
          ·
            exact List.all_eq_true.mp relieftagbinding10884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10956 : a<10956
          ·
            exact List.all_eq_true.mp relieftagbinding10932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11028 : a<11028
        ·
          by_cases s11004 : a<11004
          ·
            exact List.all_eq_true.mp relieftagbinding10980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11052 : a<11052
          ·
            exact List.all_eq_true.mp relieftagbinding11028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s11172 : a<11172
      ·
        by_cases s11124 : a<11124
        ·
          by_cases s11100 : a<11100
          ·
            exact List.all_eq_true.mp relieftagbinding11076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11148 : a<11148
          ·
            exact List.all_eq_true.mp relieftagbinding11124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11220 : a<11220
        ·
          by_cases s11196 : a<11196
          ·
            exact List.all_eq_true.mp relieftagbinding11172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11244 : a<11244
          ·
            exact List.all_eq_true.mp relieftagbinding11220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding11244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
