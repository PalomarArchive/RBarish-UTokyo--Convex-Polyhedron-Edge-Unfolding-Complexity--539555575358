module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge7020 : (List.range' 7020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7040 : (List.range' 7040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7060 : (List.range' 7060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7080 : (List.range' 7080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7100 : (List.range' 7100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7120 : (List.range' 7120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7140 : (List.range' 7140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7160 : (List.range' 7160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7180 : (List.range' 7180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7200 : (List.range' 7200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7220 : (List.range' 7220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7240 : (List.range' 7240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7260 : (List.range' 7260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7280 : (List.range' 7280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7300 : (List.range' 7300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7320 : (List.range' 7320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7340 : (List.range' 7340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7360 : (List.range' 7360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7380 : (List.range' 7380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7400 : (List.range' 7400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7420 : (List.range' 7420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7440 : (List.range' 7440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7460 : (List.range' 7460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7480 : (List.range' 7480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7500 : (List.range' 7500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7520 : (List.range' 7520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7540 : (List.range' 7540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge13 (a : Nat) (lo : 7020≤a) (hi : a<7560) : numericAngleCheck a=true := by
  by_cases s7280 : a<7280
  ·
    by_cases s7140 : a<7140
    ·
      by_cases s7080 : a<7080
      ·
        by_cases s7040 : a<7040
        ·
          exact List.all_eq_true.mp reliefangleedge7020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7060 : a<7060
          ·
            exact List.all_eq_true.mp reliefangleedge7040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7100 : a<7100
        ·
          exact List.all_eq_true.mp reliefangleedge7080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7120 : a<7120
          ·
            exact List.all_eq_true.mp reliefangleedge7100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7200 : a<7200
      ·
        by_cases s7160 : a<7160
        ·
          exact List.all_eq_true.mp reliefangleedge7140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7180 : a<7180
          ·
            exact List.all_eq_true.mp reliefangleedge7160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7240 : a<7240
        ·
          by_cases s7220 : a<7220
          ·
            exact List.all_eq_true.mp reliefangleedge7200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7260 : a<7260
          ·
            exact List.all_eq_true.mp reliefangleedge7240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7420 : a<7420
    ·
      by_cases s7340 : a<7340
      ·
        by_cases s7300 : a<7300
        ·
          exact List.all_eq_true.mp reliefangleedge7280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7320 : a<7320
          ·
            exact List.all_eq_true.mp reliefangleedge7300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7380 : a<7380
        ·
          by_cases s7360 : a<7360
          ·
            exact List.all_eq_true.mp reliefangleedge7340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7400 : a<7400
          ·
            exact List.all_eq_true.mp reliefangleedge7380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7480 : a<7480
      ·
        by_cases s7440 : a<7440
        ·
          exact List.all_eq_true.mp reliefangleedge7420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7460 : a<7460
          ·
            exact List.all_eq_true.mp reliefangleedge7440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7520 : a<7520
        ·
          by_cases s7500 : a<7500
          ·
            exact List.all_eq_true.mp reliefangleedge7480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7540 : a<7540
          ·
            exact List.all_eq_true.mp reliefangleedge7520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
