module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding1500 : (List.range' 1500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1524 : (List.range' 1524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1548 : (List.range' 1548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1572 : (List.range' 1572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1596 : (List.range' 1596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1620 : (List.range' 1620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1644 : (List.range' 1644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1668 : (List.range' 1668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1692 : (List.range' 1692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1716 : (List.range' 1716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1740 : (List.range' 1740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1764 : (List.range' 1764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1788 : (List.range' 1788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1812 : (List.range' 1812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1836 : (List.range' 1836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1860 : (List.range' 1860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1884 : (List.range' 1884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1908 : (List.range' 1908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1932 : (List.range' 1932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1956 : (List.range' 1956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1980 : (List.range' 1980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2004 : (List.range' 2004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2028 : (List.range' 2028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2052 : (List.range' 2052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2076 : (List.range' 2076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2100 : (List.range' 2100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2124 : (List.range' 2124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2148 : (List.range' 2148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2172 : (List.range' 2172 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2196 : (List.range' 2196 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2220 : (List.range' 2220 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding2244 : (List.range' 2244 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding2 (a : Nat) (lo : 1500≤a) (hi : a<2250) : quickTagTest a=true := by
  by_cases s1884 : a<1884
  ·
    by_cases s1692 : a<1692
    ·
      by_cases s1596 : a<1596
      ·
        by_cases s1548 : a<1548
        ·
          by_cases s1524 : a<1524
          ·
            exact List.all_eq_true.mp relieftagbinding1500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1572 : a<1572
          ·
            exact List.all_eq_true.mp relieftagbinding1548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1644 : a<1644
        ·
          by_cases s1620 : a<1620
          ·
            exact List.all_eq_true.mp relieftagbinding1596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1668 : a<1668
          ·
            exact List.all_eq_true.mp relieftagbinding1644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1788 : a<1788
      ·
        by_cases s1740 : a<1740
        ·
          by_cases s1716 : a<1716
          ·
            exact List.all_eq_true.mp relieftagbinding1692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1764 : a<1764
          ·
            exact List.all_eq_true.mp relieftagbinding1740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1836 : a<1836
        ·
          by_cases s1812 : a<1812
          ·
            exact List.all_eq_true.mp relieftagbinding1788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1860 : a<1860
          ·
            exact List.all_eq_true.mp relieftagbinding1836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2076 : a<2076
    ·
      by_cases s1980 : a<1980
      ·
        by_cases s1932 : a<1932
        ·
          by_cases s1908 : a<1908
          ·
            exact List.all_eq_true.mp relieftagbinding1884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1956 : a<1956
          ·
            exact List.all_eq_true.mp relieftagbinding1932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2028 : a<2028
        ·
          by_cases s2004 : a<2004
          ·
            exact List.all_eq_true.mp relieftagbinding1980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2052 : a<2052
          ·
            exact List.all_eq_true.mp relieftagbinding2028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2172 : a<2172
      ·
        by_cases s2124 : a<2124
        ·
          by_cases s2100 : a<2100
          ·
            exact List.all_eq_true.mp relieftagbinding2076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2148 : a<2148
          ·
            exact List.all_eq_true.mp relieftagbinding2124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2220 : a<2220
        ·
          by_cases s2196 : a<2196
          ·
            exact List.all_eq_true.mp relieftagbinding2172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2244 : a<2244
          ·
            exact List.all_eq_true.mp relieftagbinding2220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding2244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
