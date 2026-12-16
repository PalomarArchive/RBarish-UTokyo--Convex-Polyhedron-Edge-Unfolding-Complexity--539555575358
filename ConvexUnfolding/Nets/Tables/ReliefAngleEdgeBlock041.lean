module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge22140 : (List.range' 22140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22160 : (List.range' 22160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22180 : (List.range' 22180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22200 : (List.range' 22200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22220 : (List.range' 22220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22240 : (List.range' 22240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22260 : (List.range' 22260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22280 : (List.range' 22280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22300 : (List.range' 22300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22320 : (List.range' 22320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22340 : (List.range' 22340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22360 : (List.range' 22360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22380 : (List.range' 22380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22400 : (List.range' 22400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22420 : (List.range' 22420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22440 : (List.range' 22440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22460 : (List.range' 22460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22480 : (List.range' 22480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22500 : (List.range' 22500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22520 : (List.range' 22520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22540 : (List.range' 22540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22560 : (List.range' 22560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22580 : (List.range' 22580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22600 : (List.range' 22600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22620 : (List.range' 22620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22640 : (List.range' 22640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22660 : (List.range' 22660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge41 (a : Nat) (lo : 22140≤a) (hi : a<22680) : numericAngleCheck a=true := by
  by_cases s22400 : a<22400
  ·
    by_cases s22260 : a<22260
    ·
      by_cases s22200 : a<22200
      ·
        by_cases s22160 : a<22160
        ·
          exact List.all_eq_true.mp reliefangleedge22140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22180 : a<22180
          ·
            exact List.all_eq_true.mp reliefangleedge22160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22220 : a<22220
        ·
          exact List.all_eq_true.mp reliefangleedge22200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22240 : a<22240
          ·
            exact List.all_eq_true.mp reliefangleedge22220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s22320 : a<22320
      ·
        by_cases s22280 : a<22280
        ·
          exact List.all_eq_true.mp reliefangleedge22260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22300 : a<22300
          ·
            exact List.all_eq_true.mp reliefangleedge22280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22360 : a<22360
        ·
          by_cases s22340 : a<22340
          ·
            exact List.all_eq_true.mp reliefangleedge22320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22380 : a<22380
          ·
            exact List.all_eq_true.mp reliefangleedge22360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s22540 : a<22540
    ·
      by_cases s22460 : a<22460
      ·
        by_cases s22420 : a<22420
        ·
          exact List.all_eq_true.mp reliefangleedge22400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22440 : a<22440
          ·
            exact List.all_eq_true.mp reliefangleedge22420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22500 : a<22500
        ·
          by_cases s22480 : a<22480
          ·
            exact List.all_eq_true.mp reliefangleedge22460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22520 : a<22520
          ·
            exact List.all_eq_true.mp reliefangleedge22500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s22600 : a<22600
      ·
        by_cases s22560 : a<22560
        ·
          exact List.all_eq_true.mp reliefangleedge22540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22580 : a<22580
          ·
            exact List.all_eq_true.mp reliefangleedge22560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22640 : a<22640
        ·
          by_cases s22620 : a<22620
          ·
            exact List.all_eq_true.mp reliefangleedge22600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22660 : a<22660
          ·
            exact List.all_eq_true.mp reliefangleedge22640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
