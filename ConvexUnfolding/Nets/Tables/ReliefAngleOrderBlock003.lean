module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder1260 : (List.range' 1260 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1280 : (List.range' 1280 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1300 : (List.range' 1300 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1320 : (List.range' 1320 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1340 : (List.range' 1340 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1360 : (List.range' 1360 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1380 : (List.range' 1380 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1400 : (List.range' 1400 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1420 : (List.range' 1420 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1440 : (List.range' 1440 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1460 : (List.range' 1460 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1480 : (List.range' 1480 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1500 : (List.range' 1500 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1520 : (List.range' 1520 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1540 : (List.range' 1540 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1560 : (List.range' 1560 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1580 : (List.range' 1580 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1600 : (List.range' 1600 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1620 : (List.range' 1620 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1640 : (List.range' 1640 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder1660 : (List.range' 1660 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder3 (a : Nat) (lo : 1260≤a) (hi : a<1680) : numericOrderCheck a=true := by
  by_cases s1460 : a<1460
  ·
    by_cases s1360 : a<1360
    ·
      by_cases s1300 : a<1300
      ·
        by_cases s1280 : a<1280
        ·
          exact List.all_eq_true.mp reliefangleorder1260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder1280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1320 : a<1320
        ·
          exact List.all_eq_true.mp reliefangleorder1300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1340 : a<1340
          ·
            exact List.all_eq_true.mp reliefangleorder1320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder1340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1400 : a<1400
      ·
        by_cases s1380 : a<1380
        ·
          exact List.all_eq_true.mp reliefangleorder1360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder1380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1420 : a<1420
        ·
          exact List.all_eq_true.mp reliefangleorder1400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1440 : a<1440
          ·
            exact List.all_eq_true.mp reliefangleorder1420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder1440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1560 : a<1560
    ·
      by_cases s1500 : a<1500
      ·
        by_cases s1480 : a<1480
        ·
          exact List.all_eq_true.mp reliefangleorder1460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder1480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1520 : a<1520
        ·
          exact List.all_eq_true.mp reliefangleorder1500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1540 : a<1540
          ·
            exact List.all_eq_true.mp reliefangleorder1520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder1540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1620 : a<1620
      ·
        by_cases s1580 : a<1580
        ·
          exact List.all_eq_true.mp reliefangleorder1560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1600 : a<1600
          ·
            exact List.all_eq_true.mp reliefangleorder1580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder1600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1640 : a<1640
        ·
          exact List.all_eq_true.mp reliefangleorder1620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1660 : a<1660
          ·
            exact List.all_eq_true.mp reliefangleorder1640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder1660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
