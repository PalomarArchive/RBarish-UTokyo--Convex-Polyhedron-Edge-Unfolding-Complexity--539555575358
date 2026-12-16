module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge16200 : (List.range' 16200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16220 : (List.range' 16220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16240 : (List.range' 16240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16260 : (List.range' 16260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16280 : (List.range' 16280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16300 : (List.range' 16300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16320 : (List.range' 16320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16340 : (List.range' 16340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16360 : (List.range' 16360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16380 : (List.range' 16380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16400 : (List.range' 16400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16420 : (List.range' 16420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16440 : (List.range' 16440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16460 : (List.range' 16460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16480 : (List.range' 16480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16500 : (List.range' 16500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16520 : (List.range' 16520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16540 : (List.range' 16540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16560 : (List.range' 16560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16580 : (List.range' 16580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16600 : (List.range' 16600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16620 : (List.range' 16620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16640 : (List.range' 16640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16660 : (List.range' 16660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16680 : (List.range' 16680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16700 : (List.range' 16700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16720 : (List.range' 16720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge30 (a : Nat) (lo : 16200≤a) (hi : a<16740) : numericAngleCheck a=true := by
  by_cases s16460 : a<16460
  ·
    by_cases s16320 : a<16320
    ·
      by_cases s16260 : a<16260
      ·
        by_cases s16220 : a<16220
        ·
          exact List.all_eq_true.mp reliefangleedge16200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16240 : a<16240
          ·
            exact List.all_eq_true.mp reliefangleedge16220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16280 : a<16280
        ·
          exact List.all_eq_true.mp reliefangleedge16260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16300 : a<16300
          ·
            exact List.all_eq_true.mp reliefangleedge16280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s16380 : a<16380
      ·
        by_cases s16340 : a<16340
        ·
          exact List.all_eq_true.mp reliefangleedge16320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16360 : a<16360
          ·
            exact List.all_eq_true.mp reliefangleedge16340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16420 : a<16420
        ·
          by_cases s16400 : a<16400
          ·
            exact List.all_eq_true.mp reliefangleedge16380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16440 : a<16440
          ·
            exact List.all_eq_true.mp reliefangleedge16420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s16600 : a<16600
    ·
      by_cases s16520 : a<16520
      ·
        by_cases s16480 : a<16480
        ·
          exact List.all_eq_true.mp reliefangleedge16460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16500 : a<16500
          ·
            exact List.all_eq_true.mp reliefangleedge16480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16560 : a<16560
        ·
          by_cases s16540 : a<16540
          ·
            exact List.all_eq_true.mp reliefangleedge16520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16580 : a<16580
          ·
            exact List.all_eq_true.mp reliefangleedge16560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s16660 : a<16660
      ·
        by_cases s16620 : a<16620
        ·
          exact List.all_eq_true.mp reliefangleedge16600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16640 : a<16640
          ·
            exact List.all_eq_true.mp reliefangleedge16620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16700 : a<16700
        ·
          by_cases s16680 : a<16680
          ·
            exact List.all_eq_true.mp reliefangleedge16660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16720 : a<16720
          ·
            exact List.all_eq_true.mp reliefangleedge16700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
