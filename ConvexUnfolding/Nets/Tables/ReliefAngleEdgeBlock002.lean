module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge1080 : (List.range' 1080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1100 : (List.range' 1100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1120 : (List.range' 1120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1140 : (List.range' 1140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1160 : (List.range' 1160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1180 : (List.range' 1180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1200 : (List.range' 1200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1220 : (List.range' 1220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1240 : (List.range' 1240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1260 : (List.range' 1260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1280 : (List.range' 1280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1300 : (List.range' 1300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1320 : (List.range' 1320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1340 : (List.range' 1340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1360 : (List.range' 1360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1380 : (List.range' 1380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1400 : (List.range' 1400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1420 : (List.range' 1420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1440 : (List.range' 1440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1460 : (List.range' 1460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1480 : (List.range' 1480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1500 : (List.range' 1500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1520 : (List.range' 1520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1540 : (List.range' 1540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1560 : (List.range' 1560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1580 : (List.range' 1580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1600 : (List.range' 1600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge2 (a : Nat) (lo : 1080≤a) (hi : a<1620) : numericAngleCheck a=true := by
  by_cases s1340 : a<1340
  ·
    by_cases s1200 : a<1200
    ·
      by_cases s1140 : a<1140
      ·
        by_cases s1100 : a<1100
        ·
          exact List.all_eq_true.mp reliefangleedge1080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1120 : a<1120
          ·
            exact List.all_eq_true.mp reliefangleedge1100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1160 : a<1160
        ·
          exact List.all_eq_true.mp reliefangleedge1140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1180 : a<1180
          ·
            exact List.all_eq_true.mp reliefangleedge1160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1260 : a<1260
      ·
        by_cases s1220 : a<1220
        ·
          exact List.all_eq_true.mp reliefangleedge1200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1240 : a<1240
          ·
            exact List.all_eq_true.mp reliefangleedge1220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1300 : a<1300
        ·
          by_cases s1280 : a<1280
          ·
            exact List.all_eq_true.mp reliefangleedge1260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1320 : a<1320
          ·
            exact List.all_eq_true.mp reliefangleedge1300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1480 : a<1480
    ·
      by_cases s1400 : a<1400
      ·
        by_cases s1360 : a<1360
        ·
          exact List.all_eq_true.mp reliefangleedge1340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1380 : a<1380
          ·
            exact List.all_eq_true.mp reliefangleedge1360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1440 : a<1440
        ·
          by_cases s1420 : a<1420
          ·
            exact List.all_eq_true.mp reliefangleedge1400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1460 : a<1460
          ·
            exact List.all_eq_true.mp reliefangleedge1440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1540 : a<1540
      ·
        by_cases s1500 : a<1500
        ·
          exact List.all_eq_true.mp reliefangleedge1480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1520 : a<1520
          ·
            exact List.all_eq_true.mp reliefangleedge1500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1580 : a<1580
        ·
          by_cases s1560 : a<1560
          ·
            exact List.all_eq_true.mp reliefangleedge1540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1600 : a<1600
          ·
            exact List.all_eq_true.mp reliefangleedge1580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
