module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge28080 : (List.range' 28080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28100 : (List.range' 28100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28120 : (List.range' 28120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28140 : (List.range' 28140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28160 : (List.range' 28160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28180 : (List.range' 28180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28200 : (List.range' 28200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28220 : (List.range' 28220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28240 : (List.range' 28240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28260 : (List.range' 28260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28280 : (List.range' 28280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28300 : (List.range' 28300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28320 : (List.range' 28320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28340 : (List.range' 28340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28360 : (List.range' 28360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28380 : (List.range' 28380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28400 : (List.range' 28400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28420 : (List.range' 28420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28440 : (List.range' 28440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28460 : (List.range' 28460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28480 : (List.range' 28480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28500 : (List.range' 28500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28520 : (List.range' 28520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28540 : (List.range' 28540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28560 : (List.range' 28560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28580 : (List.range' 28580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28600 : (List.range' 28600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge52 (a : Nat) (lo : 28080≤a) (hi : a<28620) : numericAngleCheck a=true := by
  by_cases s28340 : a<28340
  ·
    by_cases s28200 : a<28200
    ·
      by_cases s28140 : a<28140
      ·
        by_cases s28100 : a<28100
        ·
          exact List.all_eq_true.mp reliefangleedge28080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28120 : a<28120
          ·
            exact List.all_eq_true.mp reliefangleedge28100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28160 : a<28160
        ·
          exact List.all_eq_true.mp reliefangleedge28140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28180 : a<28180
          ·
            exact List.all_eq_true.mp reliefangleedge28160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28260 : a<28260
      ·
        by_cases s28220 : a<28220
        ·
          exact List.all_eq_true.mp reliefangleedge28200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28240 : a<28240
          ·
            exact List.all_eq_true.mp reliefangleedge28220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28300 : a<28300
        ·
          by_cases s28280 : a<28280
          ·
            exact List.all_eq_true.mp reliefangleedge28260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28320 : a<28320
          ·
            exact List.all_eq_true.mp reliefangleedge28300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s28480 : a<28480
    ·
      by_cases s28400 : a<28400
      ·
        by_cases s28360 : a<28360
        ·
          exact List.all_eq_true.mp reliefangleedge28340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28380 : a<28380
          ·
            exact List.all_eq_true.mp reliefangleedge28360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28440 : a<28440
        ·
          by_cases s28420 : a<28420
          ·
            exact List.all_eq_true.mp reliefangleedge28400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28460 : a<28460
          ·
            exact List.all_eq_true.mp reliefangleedge28440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28540 : a<28540
      ·
        by_cases s28500 : a<28500
        ·
          exact List.all_eq_true.mp reliefangleedge28480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28520 : a<28520
          ·
            exact List.all_eq_true.mp reliefangleedge28500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28580 : a<28580
        ·
          by_cases s28560 : a<28560
          ·
            exact List.all_eq_true.mp reliefangleedge28540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28600 : a<28600
          ·
            exact List.all_eq_true.mp reliefangleedge28580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
