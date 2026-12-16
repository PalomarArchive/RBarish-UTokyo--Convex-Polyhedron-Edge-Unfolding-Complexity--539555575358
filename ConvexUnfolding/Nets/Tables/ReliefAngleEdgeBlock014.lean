module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge7560 : (List.range' 7560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7580 : (List.range' 7580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7600 : (List.range' 7600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7620 : (List.range' 7620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7640 : (List.range' 7640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7660 : (List.range' 7660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7680 : (List.range' 7680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7700 : (List.range' 7700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7720 : (List.range' 7720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7740 : (List.range' 7740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7760 : (List.range' 7760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7780 : (List.range' 7780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7800 : (List.range' 7800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7820 : (List.range' 7820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7840 : (List.range' 7840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7860 : (List.range' 7860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7880 : (List.range' 7880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7900 : (List.range' 7900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7920 : (List.range' 7920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7940 : (List.range' 7940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7960 : (List.range' 7960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7980 : (List.range' 7980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8000 : (List.range' 8000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8020 : (List.range' 8020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8040 : (List.range' 8040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8060 : (List.range' 8060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8080 : (List.range' 8080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge14 (a : Nat) (lo : 7560≤a) (hi : a<8100) : numericAngleCheck a=true := by
  by_cases s7820 : a<7820
  ·
    by_cases s7680 : a<7680
    ·
      by_cases s7620 : a<7620
      ·
        by_cases s7580 : a<7580
        ·
          exact List.all_eq_true.mp reliefangleedge7560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7600 : a<7600
          ·
            exact List.all_eq_true.mp reliefangleedge7580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7640 : a<7640
        ·
          exact List.all_eq_true.mp reliefangleedge7620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7660 : a<7660
          ·
            exact List.all_eq_true.mp reliefangleedge7640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7740 : a<7740
      ·
        by_cases s7700 : a<7700
        ·
          exact List.all_eq_true.mp reliefangleedge7680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7720 : a<7720
          ·
            exact List.all_eq_true.mp reliefangleedge7700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7780 : a<7780
        ·
          by_cases s7760 : a<7760
          ·
            exact List.all_eq_true.mp reliefangleedge7740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7800 : a<7800
          ·
            exact List.all_eq_true.mp reliefangleedge7780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7960 : a<7960
    ·
      by_cases s7880 : a<7880
      ·
        by_cases s7840 : a<7840
        ·
          exact List.all_eq_true.mp reliefangleedge7820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7860 : a<7860
          ·
            exact List.all_eq_true.mp reliefangleedge7840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7920 : a<7920
        ·
          by_cases s7900 : a<7900
          ·
            exact List.all_eq_true.mp reliefangleedge7880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7940 : a<7940
          ·
            exact List.all_eq_true.mp reliefangleedge7920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8020 : a<8020
      ·
        by_cases s7980 : a<7980
        ·
          exact List.all_eq_true.mp reliefangleedge7960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8000 : a<8000
          ·
            exact List.all_eq_true.mp reliefangleedge7980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8060 : a<8060
        ·
          by_cases s8040 : a<8040
          ·
            exact List.all_eq_true.mp reliefangleedge8020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8080 : a<8080
          ·
            exact List.all_eq_true.mp reliefangleedge8060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
