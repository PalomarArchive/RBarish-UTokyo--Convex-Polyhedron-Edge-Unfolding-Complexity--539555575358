module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge0 : (List.range' 0 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20 : (List.range' 20 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge40 : (List.range' 40 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge60 : (List.range' 60 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge80 : (List.range' 80 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge100 : (List.range' 100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge120 : (List.range' 120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge140 : (List.range' 140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge160 : (List.range' 160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge180 : (List.range' 180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge200 : (List.range' 200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge220 : (List.range' 220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge240 : (List.range' 240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge260 : (List.range' 260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge280 : (List.range' 280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge300 : (List.range' 300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge320 : (List.range' 320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge340 : (List.range' 340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge360 : (List.range' 360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge380 : (List.range' 380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge400 : (List.range' 400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge420 : (List.range' 420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge440 : (List.range' 440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge460 : (List.range' 460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge480 : (List.range' 480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge500 : (List.range' 500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge520 : (List.range' 520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge0 (a : Nat) (lo : 0≤a) (hi : a<540) : numericAngleCheck a=true := by
  by_cases s260 : a<260
  ·
    by_cases s120 : a<120
    ·
      by_cases s60 : a<60
      ·
        by_cases s20 : a<20
        ·
          exact List.all_eq_true.mp reliefangleedge0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s40 : a<40
          ·
            exact List.all_eq_true.mp reliefangleedge20 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge40 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s80 : a<80
        ·
          exact List.all_eq_true.mp reliefangleedge60 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s100 : a<100
          ·
            exact List.all_eq_true.mp reliefangleedge80 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s180 : a<180
      ·
        by_cases s140 : a<140
        ·
          exact List.all_eq_true.mp reliefangleedge120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s160 : a<160
          ·
            exact List.all_eq_true.mp reliefangleedge140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s220 : a<220
        ·
          by_cases s200 : a<200
          ·
            exact List.all_eq_true.mp reliefangleedge180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s240 : a<240
          ·
            exact List.all_eq_true.mp reliefangleedge220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s400 : a<400
    ·
      by_cases s320 : a<320
      ·
        by_cases s280 : a<280
        ·
          exact List.all_eq_true.mp reliefangleedge260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s300 : a<300
          ·
            exact List.all_eq_true.mp reliefangleedge280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s360 : a<360
        ·
          by_cases s340 : a<340
          ·
            exact List.all_eq_true.mp reliefangleedge320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s380 : a<380
          ·
            exact List.all_eq_true.mp reliefangleedge360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s460 : a<460
      ·
        by_cases s420 : a<420
        ·
          exact List.all_eq_true.mp reliefangleedge400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s440 : a<440
          ·
            exact List.all_eq_true.mp reliefangleedge420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s500 : a<500
        ·
          by_cases s480 : a<480
          ·
            exact List.all_eq_true.mp reliefangleedge460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s520 : a<520
          ·
            exact List.all_eq_true.mp reliefangleedge500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
