module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge18360 : (List.range' 18360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18380 : (List.range' 18380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18400 : (List.range' 18400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18420 : (List.range' 18420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18440 : (List.range' 18440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18460 : (List.range' 18460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18480 : (List.range' 18480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18500 : (List.range' 18500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18520 : (List.range' 18520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18540 : (List.range' 18540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18560 : (List.range' 18560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18580 : (List.range' 18580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18600 : (List.range' 18600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18620 : (List.range' 18620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18640 : (List.range' 18640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18660 : (List.range' 18660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18680 : (List.range' 18680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18700 : (List.range' 18700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18720 : (List.range' 18720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18740 : (List.range' 18740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18760 : (List.range' 18760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18780 : (List.range' 18780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18800 : (List.range' 18800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18820 : (List.range' 18820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18840 : (List.range' 18840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18860 : (List.range' 18860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18880 : (List.range' 18880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge34 (a : Nat) (lo : 18360≤a) (hi : a<18900) : numericAngleCheck a=true := by
  by_cases s18620 : a<18620
  ·
    by_cases s18480 : a<18480
    ·
      by_cases s18420 : a<18420
      ·
        by_cases s18380 : a<18380
        ·
          exact List.all_eq_true.mp reliefangleedge18360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18400 : a<18400
          ·
            exact List.all_eq_true.mp reliefangleedge18380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18440 : a<18440
        ·
          exact List.all_eq_true.mp reliefangleedge18420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18460 : a<18460
          ·
            exact List.all_eq_true.mp reliefangleedge18440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18540 : a<18540
      ·
        by_cases s18500 : a<18500
        ·
          exact List.all_eq_true.mp reliefangleedge18480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18520 : a<18520
          ·
            exact List.all_eq_true.mp reliefangleedge18500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18580 : a<18580
        ·
          by_cases s18560 : a<18560
          ·
            exact List.all_eq_true.mp reliefangleedge18540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18600 : a<18600
          ·
            exact List.all_eq_true.mp reliefangleedge18580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s18760 : a<18760
    ·
      by_cases s18680 : a<18680
      ·
        by_cases s18640 : a<18640
        ·
          exact List.all_eq_true.mp reliefangleedge18620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18660 : a<18660
          ·
            exact List.all_eq_true.mp reliefangleedge18640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18720 : a<18720
        ·
          by_cases s18700 : a<18700
          ·
            exact List.all_eq_true.mp reliefangleedge18680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18740 : a<18740
          ·
            exact List.all_eq_true.mp reliefangleedge18720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18820 : a<18820
      ·
        by_cases s18780 : a<18780
        ·
          exact List.all_eq_true.mp reliefangleedge18760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18800 : a<18800
          ·
            exact List.all_eq_true.mp reliefangleedge18780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18860 : a<18860
        ·
          by_cases s18840 : a<18840
          ·
            exact List.all_eq_true.mp reliefangleedge18820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18880 : a<18880
          ·
            exact List.all_eq_true.mp reliefangleedge18860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
