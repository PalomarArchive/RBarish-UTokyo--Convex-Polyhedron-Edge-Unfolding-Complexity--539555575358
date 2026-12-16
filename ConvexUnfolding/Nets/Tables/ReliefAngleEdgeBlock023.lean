module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge12420 : (List.range' 12420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12440 : (List.range' 12440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12460 : (List.range' 12460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12480 : (List.range' 12480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12500 : (List.range' 12500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12520 : (List.range' 12520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12540 : (List.range' 12540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12560 : (List.range' 12560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12580 : (List.range' 12580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12600 : (List.range' 12600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12620 : (List.range' 12620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12640 : (List.range' 12640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12660 : (List.range' 12660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12680 : (List.range' 12680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12700 : (List.range' 12700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12720 : (List.range' 12720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12740 : (List.range' 12740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12760 : (List.range' 12760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12780 : (List.range' 12780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12800 : (List.range' 12800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12820 : (List.range' 12820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12840 : (List.range' 12840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12860 : (List.range' 12860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12880 : (List.range' 12880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12900 : (List.range' 12900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12920 : (List.range' 12920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12940 : (List.range' 12940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge23 (a : Nat) (lo : 12420≤a) (hi : a<12960) : numericAngleCheck a=true := by
  by_cases s12680 : a<12680
  ·
    by_cases s12540 : a<12540
    ·
      by_cases s12480 : a<12480
      ·
        by_cases s12440 : a<12440
        ·
          exact List.all_eq_true.mp reliefangleedge12420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12460 : a<12460
          ·
            exact List.all_eq_true.mp reliefangleedge12440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12500 : a<12500
        ·
          exact List.all_eq_true.mp reliefangleedge12480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12520 : a<12520
          ·
            exact List.all_eq_true.mp reliefangleedge12500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s12600 : a<12600
      ·
        by_cases s12560 : a<12560
        ·
          exact List.all_eq_true.mp reliefangleedge12540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12580 : a<12580
          ·
            exact List.all_eq_true.mp reliefangleedge12560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12640 : a<12640
        ·
          by_cases s12620 : a<12620
          ·
            exact List.all_eq_true.mp reliefangleedge12600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12660 : a<12660
          ·
            exact List.all_eq_true.mp reliefangleedge12640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s12820 : a<12820
    ·
      by_cases s12740 : a<12740
      ·
        by_cases s12700 : a<12700
        ·
          exact List.all_eq_true.mp reliefangleedge12680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12720 : a<12720
          ·
            exact List.all_eq_true.mp reliefangleedge12700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12780 : a<12780
        ·
          by_cases s12760 : a<12760
          ·
            exact List.all_eq_true.mp reliefangleedge12740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12800 : a<12800
          ·
            exact List.all_eq_true.mp reliefangleedge12780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s12880 : a<12880
      ·
        by_cases s12840 : a<12840
        ·
          exact List.all_eq_true.mp reliefangleedge12820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12860 : a<12860
          ·
            exact List.all_eq_true.mp reliefangleedge12840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12920 : a<12920
        ·
          by_cases s12900 : a<12900
          ·
            exact List.all_eq_true.mp reliefangleedge12880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12940 : a<12940
          ·
            exact List.all_eq_true.mp reliefangleedge12920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
