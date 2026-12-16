module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge34560 : (List.range' 34560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34580 : (List.range' 34580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34600 : (List.range' 34600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34620 : (List.range' 34620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34640 : (List.range' 34640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34660 : (List.range' 34660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34680 : (List.range' 34680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34700 : (List.range' 34700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34720 : (List.range' 34720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34740 : (List.range' 34740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34760 : (List.range' 34760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34780 : (List.range' 34780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34800 : (List.range' 34800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34820 : (List.range' 34820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34840 : (List.range' 34840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34860 : (List.range' 34860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34880 : (List.range' 34880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34900 : (List.range' 34900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34920 : (List.range' 34920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34940 : (List.range' 34940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34960 : (List.range' 34960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34980 : (List.range' 34980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35000 : (List.range' 35000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35020 : (List.range' 35020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35040 : (List.range' 35040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35060 : (List.range' 35060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35080 : (List.range' 35080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge64 (a : Nat) (lo : 34560≤a) (hi : a<35100) : numericAngleCheck a=true := by
  by_cases s34820 : a<34820
  ·
    by_cases s34680 : a<34680
    ·
      by_cases s34620 : a<34620
      ·
        by_cases s34580 : a<34580
        ·
          exact List.all_eq_true.mp reliefangleedge34560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34600 : a<34600
          ·
            exact List.all_eq_true.mp reliefangleedge34580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34640 : a<34640
        ·
          exact List.all_eq_true.mp reliefangleedge34620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34660 : a<34660
          ·
            exact List.all_eq_true.mp reliefangleedge34640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s34740 : a<34740
      ·
        by_cases s34700 : a<34700
        ·
          exact List.all_eq_true.mp reliefangleedge34680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34720 : a<34720
          ·
            exact List.all_eq_true.mp reliefangleedge34700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34780 : a<34780
        ·
          by_cases s34760 : a<34760
          ·
            exact List.all_eq_true.mp reliefangleedge34740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34800 : a<34800
          ·
            exact List.all_eq_true.mp reliefangleedge34780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s34960 : a<34960
    ·
      by_cases s34880 : a<34880
      ·
        by_cases s34840 : a<34840
        ·
          exact List.all_eq_true.mp reliefangleedge34820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34860 : a<34860
          ·
            exact List.all_eq_true.mp reliefangleedge34840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34920 : a<34920
        ·
          by_cases s34900 : a<34900
          ·
            exact List.all_eq_true.mp reliefangleedge34880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34940 : a<34940
          ·
            exact List.all_eq_true.mp reliefangleedge34920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s35020 : a<35020
      ·
        by_cases s34980 : a<34980
        ·
          exact List.all_eq_true.mp reliefangleedge34960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35000 : a<35000
          ·
            exact List.all_eq_true.mp reliefangleedge34980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35060 : a<35060
        ·
          by_cases s35040 : a<35040
          ·
            exact List.all_eq_true.mp reliefangleedge35020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35080 : a<35080
          ·
            exact List.all_eq_true.mp reliefangleedge35060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
