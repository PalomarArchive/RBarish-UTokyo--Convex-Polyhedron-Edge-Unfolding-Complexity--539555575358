module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge17280 : (List.range' 17280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17300 : (List.range' 17300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17320 : (List.range' 17320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17340 : (List.range' 17340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17360 : (List.range' 17360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17380 : (List.range' 17380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17400 : (List.range' 17400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17420 : (List.range' 17420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17440 : (List.range' 17440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17460 : (List.range' 17460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17480 : (List.range' 17480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17500 : (List.range' 17500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17520 : (List.range' 17520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17540 : (List.range' 17540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17560 : (List.range' 17560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17580 : (List.range' 17580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17600 : (List.range' 17600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17620 : (List.range' 17620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17640 : (List.range' 17640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17660 : (List.range' 17660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17680 : (List.range' 17680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17700 : (List.range' 17700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17720 : (List.range' 17720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17740 : (List.range' 17740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17760 : (List.range' 17760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17780 : (List.range' 17780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17800 : (List.range' 17800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge32 (a : Nat) (lo : 17280≤a) (hi : a<17820) : numericAngleCheck a=true := by
  by_cases s17540 : a<17540
  ·
    by_cases s17400 : a<17400
    ·
      by_cases s17340 : a<17340
      ·
        by_cases s17300 : a<17300
        ·
          exact List.all_eq_true.mp reliefangleedge17280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17320 : a<17320
          ·
            exact List.all_eq_true.mp reliefangleedge17300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17360 : a<17360
        ·
          exact List.all_eq_true.mp reliefangleedge17340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17380 : a<17380
          ·
            exact List.all_eq_true.mp reliefangleedge17360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s17460 : a<17460
      ·
        by_cases s17420 : a<17420
        ·
          exact List.all_eq_true.mp reliefangleedge17400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17440 : a<17440
          ·
            exact List.all_eq_true.mp reliefangleedge17420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17500 : a<17500
        ·
          by_cases s17480 : a<17480
          ·
            exact List.all_eq_true.mp reliefangleedge17460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17520 : a<17520
          ·
            exact List.all_eq_true.mp reliefangleedge17500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s17680 : a<17680
    ·
      by_cases s17600 : a<17600
      ·
        by_cases s17560 : a<17560
        ·
          exact List.all_eq_true.mp reliefangleedge17540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17580 : a<17580
          ·
            exact List.all_eq_true.mp reliefangleedge17560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17640 : a<17640
        ·
          by_cases s17620 : a<17620
          ·
            exact List.all_eq_true.mp reliefangleedge17600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17660 : a<17660
          ·
            exact List.all_eq_true.mp reliefangleedge17640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s17740 : a<17740
      ·
        by_cases s17700 : a<17700
        ·
          exact List.all_eq_true.mp reliefangleedge17680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17720 : a<17720
          ·
            exact List.all_eq_true.mp reliefangleedge17700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17780 : a<17780
        ·
          by_cases s17760 : a<17760
          ·
            exact List.all_eq_true.mp reliefangleedge17740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17800 : a<17800
          ·
            exact List.all_eq_true.mp reliefangleedge17780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
