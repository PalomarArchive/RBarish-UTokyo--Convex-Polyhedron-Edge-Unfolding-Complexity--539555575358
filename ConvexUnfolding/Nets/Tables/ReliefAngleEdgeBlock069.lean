module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge37260 : (List.range' 37260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37280 : (List.range' 37280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37300 : (List.range' 37300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37320 : (List.range' 37320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37340 : (List.range' 37340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37360 : (List.range' 37360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37380 : (List.range' 37380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37400 : (List.range' 37400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37420 : (List.range' 37420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37440 : (List.range' 37440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37460 : (List.range' 37460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37480 : (List.range' 37480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37500 : (List.range' 37500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37520 : (List.range' 37520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37540 : (List.range' 37540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37560 : (List.range' 37560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37580 : (List.range' 37580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37600 : (List.range' 37600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37620 : (List.range' 37620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37640 : (List.range' 37640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37660 : (List.range' 37660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37680 : (List.range' 37680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37700 : (List.range' 37700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37720 : (List.range' 37720 17).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge69 (a : Nat) (lo : 37260≤a) (hi : a<37737) : numericAngleCheck a=true := by
  by_cases s37500 : a<37500
  ·
    by_cases s37380 : a<37380
    ·
      by_cases s37320 : a<37320
      ·
        by_cases s37280 : a<37280
        ·
          exact List.all_eq_true.mp reliefangleedge37260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37300 : a<37300
          ·
            exact List.all_eq_true.mp reliefangleedge37280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37340 : a<37340
        ·
          exact List.all_eq_true.mp reliefangleedge37320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37360 : a<37360
          ·
            exact List.all_eq_true.mp reliefangleedge37340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s37440 : a<37440
      ·
        by_cases s37400 : a<37400
        ·
          exact List.all_eq_true.mp reliefangleedge37380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37420 : a<37420
          ·
            exact List.all_eq_true.mp reliefangleedge37400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37460 : a<37460
        ·
          exact List.all_eq_true.mp reliefangleedge37440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37480 : a<37480
          ·
            exact List.all_eq_true.mp reliefangleedge37460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s37620 : a<37620
    ·
      by_cases s37560 : a<37560
      ·
        by_cases s37520 : a<37520
        ·
          exact List.all_eq_true.mp reliefangleedge37500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37540 : a<37540
          ·
            exact List.all_eq_true.mp reliefangleedge37520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37580 : a<37580
        ·
          exact List.all_eq_true.mp reliefangleedge37560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37600 : a<37600
          ·
            exact List.all_eq_true.mp reliefangleedge37580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s37680 : a<37680
      ·
        by_cases s37640 : a<37640
        ·
          exact List.all_eq_true.mp reliefangleedge37620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37660 : a<37660
          ·
            exact List.all_eq_true.mp reliefangleedge37640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37700 : a<37700
        ·
          exact List.all_eq_true.mp reliefangleedge37680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37720 : a<37720
          ·
            exact List.all_eq_true.mp reliefangleedge37700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
