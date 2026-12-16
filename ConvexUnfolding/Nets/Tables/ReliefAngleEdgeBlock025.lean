module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge13500 : (List.range' 13500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13520 : (List.range' 13520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13540 : (List.range' 13540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13560 : (List.range' 13560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13580 : (List.range' 13580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13600 : (List.range' 13600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13620 : (List.range' 13620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13640 : (List.range' 13640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13660 : (List.range' 13660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13680 : (List.range' 13680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13700 : (List.range' 13700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13720 : (List.range' 13720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13740 : (List.range' 13740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13760 : (List.range' 13760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13780 : (List.range' 13780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13800 : (List.range' 13800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13820 : (List.range' 13820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13840 : (List.range' 13840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13860 : (List.range' 13860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13880 : (List.range' 13880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13900 : (List.range' 13900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13920 : (List.range' 13920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13940 : (List.range' 13940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13960 : (List.range' 13960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13980 : (List.range' 13980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14000 : (List.range' 14000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge14020 : (List.range' 14020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge25 (a : Nat) (lo : 13500≤a) (hi : a<14040) : numericAngleCheck a=true := by
  by_cases s13760 : a<13760
  ·
    by_cases s13620 : a<13620
    ·
      by_cases s13560 : a<13560
      ·
        by_cases s13520 : a<13520
        ·
          exact List.all_eq_true.mp reliefangleedge13500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13540 : a<13540
          ·
            exact List.all_eq_true.mp reliefangleedge13520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13580 : a<13580
        ·
          exact List.all_eq_true.mp reliefangleedge13560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13600 : a<13600
          ·
            exact List.all_eq_true.mp reliefangleedge13580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13680 : a<13680
      ·
        by_cases s13640 : a<13640
        ·
          exact List.all_eq_true.mp reliefangleedge13620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13660 : a<13660
          ·
            exact List.all_eq_true.mp reliefangleedge13640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13720 : a<13720
        ·
          by_cases s13700 : a<13700
          ·
            exact List.all_eq_true.mp reliefangleedge13680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13740 : a<13740
          ·
            exact List.all_eq_true.mp reliefangleedge13720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13900 : a<13900
    ·
      by_cases s13820 : a<13820
      ·
        by_cases s13780 : a<13780
        ·
          exact List.all_eq_true.mp reliefangleedge13760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13800 : a<13800
          ·
            exact List.all_eq_true.mp reliefangleedge13780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13860 : a<13860
        ·
          by_cases s13840 : a<13840
          ·
            exact List.all_eq_true.mp reliefangleedge13820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13880 : a<13880
          ·
            exact List.all_eq_true.mp reliefangleedge13860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13960 : a<13960
      ·
        by_cases s13920 : a<13920
        ·
          exact List.all_eq_true.mp reliefangleedge13900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13940 : a<13940
          ·
            exact List.all_eq_true.mp reliefangleedge13920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14000 : a<14000
        ·
          by_cases s13980 : a<13980
          ·
            exact List.all_eq_true.mp reliefangleedge13960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14020 : a<14020
          ·
            exact List.all_eq_true.mp reliefangleedge14000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge14020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
