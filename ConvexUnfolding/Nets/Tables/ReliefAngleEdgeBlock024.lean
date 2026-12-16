module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge12960 : (List.range' 12960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12980 : (List.range' 12980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13000 : (List.range' 13000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13020 : (List.range' 13020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13040 : (List.range' 13040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13060 : (List.range' 13060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13080 : (List.range' 13080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13100 : (List.range' 13100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13120 : (List.range' 13120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13140 : (List.range' 13140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13160 : (List.range' 13160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13180 : (List.range' 13180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13200 : (List.range' 13200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13220 : (List.range' 13220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13240 : (List.range' 13240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13260 : (List.range' 13260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13280 : (List.range' 13280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13300 : (List.range' 13300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13320 : (List.range' 13320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13340 : (List.range' 13340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13360 : (List.range' 13360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13380 : (List.range' 13380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13400 : (List.range' 13400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13420 : (List.range' 13420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13440 : (List.range' 13440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13460 : (List.range' 13460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge13480 : (List.range' 13480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge24 (a : Nat) (lo : 12960≤a) (hi : a<13500) : numericAngleCheck a=true := by
  by_cases s13220 : a<13220
  ·
    by_cases s13080 : a<13080
    ·
      by_cases s13020 : a<13020
      ·
        by_cases s12980 : a<12980
        ·
          exact List.all_eq_true.mp reliefangleedge12960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13000 : a<13000
          ·
            exact List.all_eq_true.mp reliefangleedge12980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13040 : a<13040
        ·
          exact List.all_eq_true.mp reliefangleedge13020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13060 : a<13060
          ·
            exact List.all_eq_true.mp reliefangleedge13040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13140 : a<13140
      ·
        by_cases s13100 : a<13100
        ·
          exact List.all_eq_true.mp reliefangleedge13080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13120 : a<13120
          ·
            exact List.all_eq_true.mp reliefangleedge13100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13180 : a<13180
        ·
          by_cases s13160 : a<13160
          ·
            exact List.all_eq_true.mp reliefangleedge13140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13200 : a<13200
          ·
            exact List.all_eq_true.mp reliefangleedge13180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13360 : a<13360
    ·
      by_cases s13280 : a<13280
      ·
        by_cases s13240 : a<13240
        ·
          exact List.all_eq_true.mp reliefangleedge13220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13260 : a<13260
          ·
            exact List.all_eq_true.mp reliefangleedge13240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13320 : a<13320
        ·
          by_cases s13300 : a<13300
          ·
            exact List.all_eq_true.mp reliefangleedge13280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13340 : a<13340
          ·
            exact List.all_eq_true.mp reliefangleedge13320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13420 : a<13420
      ·
        by_cases s13380 : a<13380
        ·
          exact List.all_eq_true.mp reliefangleedge13360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13400 : a<13400
          ·
            exact List.all_eq_true.mp reliefangleedge13380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13460 : a<13460
        ·
          by_cases s13440 : a<13440
          ·
            exact List.all_eq_true.mp reliefangleedge13420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13480 : a<13480
          ·
            exact List.all_eq_true.mp reliefangleedge13460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge13480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
