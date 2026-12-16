module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge10260 : (List.range' 10260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10280 : (List.range' 10280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10300 : (List.range' 10300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10320 : (List.range' 10320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10340 : (List.range' 10340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10360 : (List.range' 10360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10380 : (List.range' 10380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10400 : (List.range' 10400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10420 : (List.range' 10420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10440 : (List.range' 10440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10460 : (List.range' 10460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10480 : (List.range' 10480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10500 : (List.range' 10500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10520 : (List.range' 10520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10540 : (List.range' 10540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10560 : (List.range' 10560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10580 : (List.range' 10580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10600 : (List.range' 10600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10620 : (List.range' 10620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10640 : (List.range' 10640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10660 : (List.range' 10660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10680 : (List.range' 10680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10700 : (List.range' 10700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10720 : (List.range' 10720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10740 : (List.range' 10740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10760 : (List.range' 10760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10780 : (List.range' 10780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge19 (a : Nat) (lo : 10260≤a) (hi : a<10800) : numericAngleCheck a=true := by
  by_cases s10520 : a<10520
  ·
    by_cases s10380 : a<10380
    ·
      by_cases s10320 : a<10320
      ·
        by_cases s10280 : a<10280
        ·
          exact List.all_eq_true.mp reliefangleedge10260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10300 : a<10300
          ·
            exact List.all_eq_true.mp reliefangleedge10280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10340 : a<10340
        ·
          exact List.all_eq_true.mp reliefangleedge10320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10360 : a<10360
          ·
            exact List.all_eq_true.mp reliefangleedge10340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s10440 : a<10440
      ·
        by_cases s10400 : a<10400
        ·
          exact List.all_eq_true.mp reliefangleedge10380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10420 : a<10420
          ·
            exact List.all_eq_true.mp reliefangleedge10400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10480 : a<10480
        ·
          by_cases s10460 : a<10460
          ·
            exact List.all_eq_true.mp reliefangleedge10440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10500 : a<10500
          ·
            exact List.all_eq_true.mp reliefangleedge10480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s10660 : a<10660
    ·
      by_cases s10580 : a<10580
      ·
        by_cases s10540 : a<10540
        ·
          exact List.all_eq_true.mp reliefangleedge10520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10560 : a<10560
          ·
            exact List.all_eq_true.mp reliefangleedge10540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10620 : a<10620
        ·
          by_cases s10600 : a<10600
          ·
            exact List.all_eq_true.mp reliefangleedge10580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10640 : a<10640
          ·
            exact List.all_eq_true.mp reliefangleedge10620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s10720 : a<10720
      ·
        by_cases s10680 : a<10680
        ·
          exact List.all_eq_true.mp reliefangleedge10660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10700 : a<10700
          ·
            exact List.all_eq_true.mp reliefangleedge10680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10760 : a<10760
        ·
          by_cases s10740 : a<10740
          ·
            exact List.all_eq_true.mp reliefangleedge10720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10780 : a<10780
          ·
            exact List.all_eq_true.mp reliefangleedge10760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
