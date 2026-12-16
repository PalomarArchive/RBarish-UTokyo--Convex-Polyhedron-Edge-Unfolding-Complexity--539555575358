module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge31320 : (List.range' 31320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31340 : (List.range' 31340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31360 : (List.range' 31360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31380 : (List.range' 31380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31400 : (List.range' 31400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31420 : (List.range' 31420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31440 : (List.range' 31440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31460 : (List.range' 31460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31480 : (List.range' 31480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31500 : (List.range' 31500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31520 : (List.range' 31520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31540 : (List.range' 31540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31560 : (List.range' 31560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31580 : (List.range' 31580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31600 : (List.range' 31600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31620 : (List.range' 31620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31640 : (List.range' 31640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31660 : (List.range' 31660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31680 : (List.range' 31680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31700 : (List.range' 31700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31720 : (List.range' 31720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31740 : (List.range' 31740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31760 : (List.range' 31760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31780 : (List.range' 31780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31800 : (List.range' 31800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31820 : (List.range' 31820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31840 : (List.range' 31840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge58 (a : Nat) (lo : 31320≤a) (hi : a<31860) : numericAngleCheck a=true := by
  by_cases s31580 : a<31580
  ·
    by_cases s31440 : a<31440
    ·
      by_cases s31380 : a<31380
      ·
        by_cases s31340 : a<31340
        ·
          exact List.all_eq_true.mp reliefangleedge31320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31360 : a<31360
          ·
            exact List.all_eq_true.mp reliefangleedge31340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31400 : a<31400
        ·
          exact List.all_eq_true.mp reliefangleedge31380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31420 : a<31420
          ·
            exact List.all_eq_true.mp reliefangleedge31400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31500 : a<31500
      ·
        by_cases s31460 : a<31460
        ·
          exact List.all_eq_true.mp reliefangleedge31440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31480 : a<31480
          ·
            exact List.all_eq_true.mp reliefangleedge31460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31540 : a<31540
        ·
          by_cases s31520 : a<31520
          ·
            exact List.all_eq_true.mp reliefangleedge31500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31560 : a<31560
          ·
            exact List.all_eq_true.mp reliefangleedge31540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31720 : a<31720
    ·
      by_cases s31640 : a<31640
      ·
        by_cases s31600 : a<31600
        ·
          exact List.all_eq_true.mp reliefangleedge31580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31620 : a<31620
          ·
            exact List.all_eq_true.mp reliefangleedge31600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31680 : a<31680
        ·
          by_cases s31660 : a<31660
          ·
            exact List.all_eq_true.mp reliefangleedge31640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31700 : a<31700
          ·
            exact List.all_eq_true.mp reliefangleedge31680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31780 : a<31780
      ·
        by_cases s31740 : a<31740
        ·
          exact List.all_eq_true.mp reliefangleedge31720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31760 : a<31760
          ·
            exact List.all_eq_true.mp reliefangleedge31740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31820 : a<31820
        ·
          by_cases s31800 : a<31800
          ·
            exact List.all_eq_true.mp reliefangleedge31780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31840 : a<31840
          ·
            exact List.all_eq_true.mp reliefangleedge31820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
