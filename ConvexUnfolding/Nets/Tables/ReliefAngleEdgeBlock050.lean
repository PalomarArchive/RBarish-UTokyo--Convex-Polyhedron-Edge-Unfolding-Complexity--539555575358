module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge27000 : (List.range' 27000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27020 : (List.range' 27020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27040 : (List.range' 27040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27060 : (List.range' 27060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27080 : (List.range' 27080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27100 : (List.range' 27100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27120 : (List.range' 27120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27140 : (List.range' 27140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27160 : (List.range' 27160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27180 : (List.range' 27180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27200 : (List.range' 27200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27220 : (List.range' 27220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27240 : (List.range' 27240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27260 : (List.range' 27260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27280 : (List.range' 27280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27300 : (List.range' 27300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27320 : (List.range' 27320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27340 : (List.range' 27340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27360 : (List.range' 27360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27380 : (List.range' 27380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27400 : (List.range' 27400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27420 : (List.range' 27420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27440 : (List.range' 27440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27460 : (List.range' 27460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27480 : (List.range' 27480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27500 : (List.range' 27500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27520 : (List.range' 27520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge50 (a : Nat) (lo : 27000≤a) (hi : a<27540) : numericAngleCheck a=true := by
  by_cases s27260 : a<27260
  ·
    by_cases s27120 : a<27120
    ·
      by_cases s27060 : a<27060
      ·
        by_cases s27020 : a<27020
        ·
          exact List.all_eq_true.mp reliefangleedge27000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27040 : a<27040
          ·
            exact List.all_eq_true.mp reliefangleedge27020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27080 : a<27080
        ·
          exact List.all_eq_true.mp reliefangleedge27060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27100 : a<27100
          ·
            exact List.all_eq_true.mp reliefangleedge27080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s27180 : a<27180
      ·
        by_cases s27140 : a<27140
        ·
          exact List.all_eq_true.mp reliefangleedge27120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27160 : a<27160
          ·
            exact List.all_eq_true.mp reliefangleedge27140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27220 : a<27220
        ·
          by_cases s27200 : a<27200
          ·
            exact List.all_eq_true.mp reliefangleedge27180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27240 : a<27240
          ·
            exact List.all_eq_true.mp reliefangleedge27220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s27400 : a<27400
    ·
      by_cases s27320 : a<27320
      ·
        by_cases s27280 : a<27280
        ·
          exact List.all_eq_true.mp reliefangleedge27260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27300 : a<27300
          ·
            exact List.all_eq_true.mp reliefangleedge27280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27360 : a<27360
        ·
          by_cases s27340 : a<27340
          ·
            exact List.all_eq_true.mp reliefangleedge27320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27380 : a<27380
          ·
            exact List.all_eq_true.mp reliefangleedge27360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s27460 : a<27460
      ·
        by_cases s27420 : a<27420
        ·
          exact List.all_eq_true.mp reliefangleedge27400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27440 : a<27440
          ·
            exact List.all_eq_true.mp reliefangleedge27420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27500 : a<27500
        ·
          by_cases s27480 : a<27480
          ·
            exact List.all_eq_true.mp reliefangleedge27460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27520 : a<27520
          ·
            exact List.all_eq_true.mp reliefangleedge27500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
