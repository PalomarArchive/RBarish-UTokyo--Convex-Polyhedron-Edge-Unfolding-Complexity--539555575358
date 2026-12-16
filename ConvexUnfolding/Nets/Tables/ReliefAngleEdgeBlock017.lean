module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge9180 : (List.range' 9180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9200 : (List.range' 9200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9220 : (List.range' 9220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9240 : (List.range' 9240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9260 : (List.range' 9260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9280 : (List.range' 9280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9300 : (List.range' 9300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9320 : (List.range' 9320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9340 : (List.range' 9340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9360 : (List.range' 9360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9380 : (List.range' 9380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9400 : (List.range' 9400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9420 : (List.range' 9420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9440 : (List.range' 9440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9460 : (List.range' 9460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9480 : (List.range' 9480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9500 : (List.range' 9500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9520 : (List.range' 9520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9540 : (List.range' 9540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9560 : (List.range' 9560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9580 : (List.range' 9580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9600 : (List.range' 9600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9620 : (List.range' 9620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9640 : (List.range' 9640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9660 : (List.range' 9660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9680 : (List.range' 9680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9700 : (List.range' 9700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge17 (a : Nat) (lo : 9180≤a) (hi : a<9720) : numericAngleCheck a=true := by
  by_cases s9440 : a<9440
  ·
    by_cases s9300 : a<9300
    ·
      by_cases s9240 : a<9240
      ·
        by_cases s9200 : a<9200
        ·
          exact List.all_eq_true.mp reliefangleedge9180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9220 : a<9220
          ·
            exact List.all_eq_true.mp reliefangleedge9200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9260 : a<9260
        ·
          exact List.all_eq_true.mp reliefangleedge9240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9280 : a<9280
          ·
            exact List.all_eq_true.mp reliefangleedge9260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s9360 : a<9360
      ·
        by_cases s9320 : a<9320
        ·
          exact List.all_eq_true.mp reliefangleedge9300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9340 : a<9340
          ·
            exact List.all_eq_true.mp reliefangleedge9320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9400 : a<9400
        ·
          by_cases s9380 : a<9380
          ·
            exact List.all_eq_true.mp reliefangleedge9360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9420 : a<9420
          ·
            exact List.all_eq_true.mp reliefangleedge9400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s9580 : a<9580
    ·
      by_cases s9500 : a<9500
      ·
        by_cases s9460 : a<9460
        ·
          exact List.all_eq_true.mp reliefangleedge9440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9480 : a<9480
          ·
            exact List.all_eq_true.mp reliefangleedge9460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9540 : a<9540
        ·
          by_cases s9520 : a<9520
          ·
            exact List.all_eq_true.mp reliefangleedge9500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9560 : a<9560
          ·
            exact List.all_eq_true.mp reliefangleedge9540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s9640 : a<9640
      ·
        by_cases s9600 : a<9600
        ·
          exact List.all_eq_true.mp reliefangleedge9580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9620 : a<9620
          ·
            exact List.all_eq_true.mp reliefangleedge9600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9680 : a<9680
        ·
          by_cases s9660 : a<9660
          ·
            exact List.all_eq_true.mp reliefangleedge9640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9700 : a<9700
          ·
            exact List.all_eq_true.mp reliefangleedge9680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
