module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge30240 : (List.range' 30240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30260 : (List.range' 30260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30280 : (List.range' 30280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30300 : (List.range' 30300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30320 : (List.range' 30320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30340 : (List.range' 30340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30360 : (List.range' 30360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30380 : (List.range' 30380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30400 : (List.range' 30400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30420 : (List.range' 30420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30440 : (List.range' 30440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30460 : (List.range' 30460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30480 : (List.range' 30480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30500 : (List.range' 30500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30520 : (List.range' 30520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30540 : (List.range' 30540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30560 : (List.range' 30560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30580 : (List.range' 30580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30600 : (List.range' 30600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30620 : (List.range' 30620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30640 : (List.range' 30640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30660 : (List.range' 30660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30680 : (List.range' 30680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30700 : (List.range' 30700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30720 : (List.range' 30720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30740 : (List.range' 30740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30760 : (List.range' 30760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge56 (a : Nat) (lo : 30240≤a) (hi : a<30780) : numericAngleCheck a=true := by
  by_cases s30500 : a<30500
  ·
    by_cases s30360 : a<30360
    ·
      by_cases s30300 : a<30300
      ·
        by_cases s30260 : a<30260
        ·
          exact List.all_eq_true.mp reliefangleedge30240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30280 : a<30280
          ·
            exact List.all_eq_true.mp reliefangleedge30260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30320 : a<30320
        ·
          exact List.all_eq_true.mp reliefangleedge30300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30340 : a<30340
          ·
            exact List.all_eq_true.mp reliefangleedge30320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30420 : a<30420
      ·
        by_cases s30380 : a<30380
        ·
          exact List.all_eq_true.mp reliefangleedge30360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30400 : a<30400
          ·
            exact List.all_eq_true.mp reliefangleedge30380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30460 : a<30460
        ·
          by_cases s30440 : a<30440
          ·
            exact List.all_eq_true.mp reliefangleedge30420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30480 : a<30480
          ·
            exact List.all_eq_true.mp reliefangleedge30460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30640 : a<30640
    ·
      by_cases s30560 : a<30560
      ·
        by_cases s30520 : a<30520
        ·
          exact List.all_eq_true.mp reliefangleedge30500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30540 : a<30540
          ·
            exact List.all_eq_true.mp reliefangleedge30520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30600 : a<30600
        ·
          by_cases s30580 : a<30580
          ·
            exact List.all_eq_true.mp reliefangleedge30560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30620 : a<30620
          ·
            exact List.all_eq_true.mp reliefangleedge30600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30700 : a<30700
      ·
        by_cases s30660 : a<30660
        ·
          exact List.all_eq_true.mp reliefangleedge30640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30680 : a<30680
          ·
            exact List.all_eq_true.mp reliefangleedge30660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30740 : a<30740
        ·
          by_cases s30720 : a<30720
          ·
            exact List.all_eq_true.mp reliefangleedge30700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30760 : a<30760
          ·
            exact List.all_eq_true.mp reliefangleedge30740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
