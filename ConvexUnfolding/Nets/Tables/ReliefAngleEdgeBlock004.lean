module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge2160 : (List.range' 2160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2180 : (List.range' 2180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2200 : (List.range' 2200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2220 : (List.range' 2220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2240 : (List.range' 2240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2260 : (List.range' 2260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2280 : (List.range' 2280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2300 : (List.range' 2300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2320 : (List.range' 2320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2340 : (List.range' 2340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2360 : (List.range' 2360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2380 : (List.range' 2380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2400 : (List.range' 2400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2420 : (List.range' 2420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2440 : (List.range' 2440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2460 : (List.range' 2460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2480 : (List.range' 2480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2500 : (List.range' 2500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2520 : (List.range' 2520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2540 : (List.range' 2540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2560 : (List.range' 2560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2580 : (List.range' 2580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2600 : (List.range' 2600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2620 : (List.range' 2620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2640 : (List.range' 2640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2660 : (List.range' 2660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge2680 : (List.range' 2680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge4 (a : Nat) (lo : 2160≤a) (hi : a<2700) : numericAngleCheck a=true := by
  by_cases s2420 : a<2420
  ·
    by_cases s2280 : a<2280
    ·
      by_cases s2220 : a<2220
      ·
        by_cases s2180 : a<2180
        ·
          exact List.all_eq_true.mp reliefangleedge2160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2200 : a<2200
          ·
            exact List.all_eq_true.mp reliefangleedge2180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2240 : a<2240
        ·
          exact List.all_eq_true.mp reliefangleedge2220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2260 : a<2260
          ·
            exact List.all_eq_true.mp reliefangleedge2240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2340 : a<2340
      ·
        by_cases s2300 : a<2300
        ·
          exact List.all_eq_true.mp reliefangleedge2280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2320 : a<2320
          ·
            exact List.all_eq_true.mp reliefangleedge2300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2380 : a<2380
        ·
          by_cases s2360 : a<2360
          ·
            exact List.all_eq_true.mp reliefangleedge2340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2400 : a<2400
          ·
            exact List.all_eq_true.mp reliefangleedge2380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2560 : a<2560
    ·
      by_cases s2480 : a<2480
      ·
        by_cases s2440 : a<2440
        ·
          exact List.all_eq_true.mp reliefangleedge2420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2460 : a<2460
          ·
            exact List.all_eq_true.mp reliefangleedge2440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2520 : a<2520
        ·
          by_cases s2500 : a<2500
          ·
            exact List.all_eq_true.mp reliefangleedge2480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2540 : a<2540
          ·
            exact List.all_eq_true.mp reliefangleedge2520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2620 : a<2620
      ·
        by_cases s2580 : a<2580
        ·
          exact List.all_eq_true.mp reliefangleedge2560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2600 : a<2600
          ·
            exact List.all_eq_true.mp reliefangleedge2580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2660 : a<2660
        ·
          by_cases s2640 : a<2640
          ·
            exact List.all_eq_true.mp reliefangleedge2620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2680 : a<2680
          ·
            exact List.all_eq_true.mp reliefangleedge2660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge2680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
