module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieffacedelta1680 : (List.range' 1680 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1700 : (List.range' 1700 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1720 : (List.range' 1720 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1740 : (List.range' 1740 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1760 : (List.range' 1760 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1780 : (List.range' 1780 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1800 : (List.range' 1800 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1820 : (List.range' 1820 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1840 : (List.range' 1840 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1860 : (List.range' 1860 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1880 : (List.range' 1880 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1900 : (List.range' 1900 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1920 : (List.range' 1920 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1940 : (List.range' 1940 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1960 : (List.range' 1960 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1980 : (List.range' 1980 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2000 : (List.range' 2000 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2020 : (List.range' 2020 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2040 : (List.range' 2040 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2060 : (List.range' 2060 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2080 : (List.range' 2080 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
theorem checkRegionReliefFaceDelta4 (a : Nat) (lo : 1680≤a) (hi : a<2100) : deltaCheck a=true := by
  by_cases s1880 : a<1880
  ·
    by_cases s1780 : a<1780
    ·
      by_cases s1720 : a<1720
      ·
        by_cases s1700 : a<1700
        ·
          exact List.all_eq_true.mp relieffacedelta1680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta1700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1740 : a<1740
        ·
          exact List.all_eq_true.mp relieffacedelta1720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1760 : a<1760
          ·
            exact List.all_eq_true.mp relieffacedelta1740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta1760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1820 : a<1820
      ·
        by_cases s1800 : a<1800
        ·
          exact List.all_eq_true.mp relieffacedelta1780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta1800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1840 : a<1840
        ·
          exact List.all_eq_true.mp relieffacedelta1820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1860 : a<1860
          ·
            exact List.all_eq_true.mp relieffacedelta1840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta1860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1980 : a<1980
    ·
      by_cases s1920 : a<1920
      ·
        by_cases s1900 : a<1900
        ·
          exact List.all_eq_true.mp relieffacedelta1880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta1900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1940 : a<1940
        ·
          exact List.all_eq_true.mp relieffacedelta1920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1960 : a<1960
          ·
            exact List.all_eq_true.mp relieffacedelta1940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta1960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2040 : a<2040
      ·
        by_cases s2000 : a<2000
        ·
          exact List.all_eq_true.mp relieffacedelta1980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2020 : a<2020
          ·
            exact List.all_eq_true.mp relieffacedelta2000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta2020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2060 : a<2060
        ·
          exact List.all_eq_true.mp relieffacedelta2040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2080 : a<2080
          ·
            exact List.all_eq_true.mp relieffacedelta2060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta2080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
