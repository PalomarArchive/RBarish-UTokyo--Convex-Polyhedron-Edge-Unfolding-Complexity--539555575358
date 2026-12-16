module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge23220 : (List.range' 23220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23240 : (List.range' 23240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23260 : (List.range' 23260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23280 : (List.range' 23280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23300 : (List.range' 23300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23320 : (List.range' 23320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23340 : (List.range' 23340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23360 : (List.range' 23360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23380 : (List.range' 23380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23400 : (List.range' 23400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23420 : (List.range' 23420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23440 : (List.range' 23440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23460 : (List.range' 23460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23480 : (List.range' 23480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23500 : (List.range' 23500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23520 : (List.range' 23520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23540 : (List.range' 23540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23560 : (List.range' 23560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23580 : (List.range' 23580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23600 : (List.range' 23600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23620 : (List.range' 23620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23640 : (List.range' 23640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23660 : (List.range' 23660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23680 : (List.range' 23680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23700 : (List.range' 23700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23720 : (List.range' 23720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23740 : (List.range' 23740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge43 (a : Nat) (lo : 23220≤a) (hi : a<23760) : numericAngleCheck a=true := by
  by_cases s23480 : a<23480
  ·
    by_cases s23340 : a<23340
    ·
      by_cases s23280 : a<23280
      ·
        by_cases s23240 : a<23240
        ·
          exact List.all_eq_true.mp reliefangleedge23220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23260 : a<23260
          ·
            exact List.all_eq_true.mp reliefangleedge23240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23300 : a<23300
        ·
          exact List.all_eq_true.mp reliefangleedge23280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23320 : a<23320
          ·
            exact List.all_eq_true.mp reliefangleedge23300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23400 : a<23400
      ·
        by_cases s23360 : a<23360
        ·
          exact List.all_eq_true.mp reliefangleedge23340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23380 : a<23380
          ·
            exact List.all_eq_true.mp reliefangleedge23360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23440 : a<23440
        ·
          by_cases s23420 : a<23420
          ·
            exact List.all_eq_true.mp reliefangleedge23400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23460 : a<23460
          ·
            exact List.all_eq_true.mp reliefangleedge23440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s23620 : a<23620
    ·
      by_cases s23540 : a<23540
      ·
        by_cases s23500 : a<23500
        ·
          exact List.all_eq_true.mp reliefangleedge23480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23520 : a<23520
          ·
            exact List.all_eq_true.mp reliefangleedge23500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23580 : a<23580
        ·
          by_cases s23560 : a<23560
          ·
            exact List.all_eq_true.mp reliefangleedge23540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23600 : a<23600
          ·
            exact List.all_eq_true.mp reliefangleedge23580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23680 : a<23680
      ·
        by_cases s23640 : a<23640
        ·
          exact List.all_eq_true.mp reliefangleedge23620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23660 : a<23660
          ·
            exact List.all_eq_true.mp reliefangleedge23640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23720 : a<23720
        ·
          by_cases s23700 : a<23700
          ·
            exact List.all_eq_true.mp reliefangleedge23680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23740 : a<23740
          ·
            exact List.all_eq_true.mp reliefangleedge23720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
