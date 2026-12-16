module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge8100 : (List.range' 8100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8120 : (List.range' 8120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8140 : (List.range' 8140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8160 : (List.range' 8160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8180 : (List.range' 8180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8200 : (List.range' 8200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8220 : (List.range' 8220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8240 : (List.range' 8240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8260 : (List.range' 8260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8280 : (List.range' 8280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8300 : (List.range' 8300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8320 : (List.range' 8320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8340 : (List.range' 8340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8360 : (List.range' 8360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8380 : (List.range' 8380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8400 : (List.range' 8400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8420 : (List.range' 8420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8440 : (List.range' 8440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8460 : (List.range' 8460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8480 : (List.range' 8480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8500 : (List.range' 8500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8520 : (List.range' 8520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8540 : (List.range' 8540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8560 : (List.range' 8560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8580 : (List.range' 8580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8600 : (List.range' 8600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8620 : (List.range' 8620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge15 (a : Nat) (lo : 8100≤a) (hi : a<8640) : numericAngleCheck a=true := by
  by_cases s8360 : a<8360
  ·
    by_cases s8220 : a<8220
    ·
      by_cases s8160 : a<8160
      ·
        by_cases s8120 : a<8120
        ·
          exact List.all_eq_true.mp reliefangleedge8100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8140 : a<8140
          ·
            exact List.all_eq_true.mp reliefangleedge8120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8180 : a<8180
        ·
          exact List.all_eq_true.mp reliefangleedge8160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8200 : a<8200
          ·
            exact List.all_eq_true.mp reliefangleedge8180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8280 : a<8280
      ·
        by_cases s8240 : a<8240
        ·
          exact List.all_eq_true.mp reliefangleedge8220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8260 : a<8260
          ·
            exact List.all_eq_true.mp reliefangleedge8240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8320 : a<8320
        ·
          by_cases s8300 : a<8300
          ·
            exact List.all_eq_true.mp reliefangleedge8280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8340 : a<8340
          ·
            exact List.all_eq_true.mp reliefangleedge8320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8500 : a<8500
    ·
      by_cases s8420 : a<8420
      ·
        by_cases s8380 : a<8380
        ·
          exact List.all_eq_true.mp reliefangleedge8360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8400 : a<8400
          ·
            exact List.all_eq_true.mp reliefangleedge8380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8460 : a<8460
        ·
          by_cases s8440 : a<8440
          ·
            exact List.all_eq_true.mp reliefangleedge8420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8480 : a<8480
          ·
            exact List.all_eq_true.mp reliefangleedge8460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8560 : a<8560
      ·
        by_cases s8520 : a<8520
        ·
          exact List.all_eq_true.mp reliefangleedge8500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8540 : a<8540
          ·
            exact List.all_eq_true.mp reliefangleedge8520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8600 : a<8600
        ·
          by_cases s8580 : a<8580
          ·
            exact List.all_eq_true.mp reliefangleedge8560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8620 : a<8620
          ·
            exact List.all_eq_true.mp reliefangleedge8600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
