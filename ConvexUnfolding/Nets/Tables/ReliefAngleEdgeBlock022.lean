module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge11880 : (List.range' 11880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11900 : (List.range' 11900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11920 : (List.range' 11920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11940 : (List.range' 11940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11960 : (List.range' 11960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11980 : (List.range' 11980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12000 : (List.range' 12000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12020 : (List.range' 12020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12040 : (List.range' 12040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12060 : (List.range' 12060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12080 : (List.range' 12080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12100 : (List.range' 12100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12120 : (List.range' 12120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12140 : (List.range' 12140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12160 : (List.range' 12160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12180 : (List.range' 12180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12200 : (List.range' 12200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12220 : (List.range' 12220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12240 : (List.range' 12240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12260 : (List.range' 12260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12280 : (List.range' 12280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12300 : (List.range' 12300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12320 : (List.range' 12320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12340 : (List.range' 12340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12360 : (List.range' 12360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12380 : (List.range' 12380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge12400 : (List.range' 12400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge22 (a : Nat) (lo : 11880≤a) (hi : a<12420) : numericAngleCheck a=true := by
  by_cases s12140 : a<12140
  ·
    by_cases s12000 : a<12000
    ·
      by_cases s11940 : a<11940
      ·
        by_cases s11900 : a<11900
        ·
          exact List.all_eq_true.mp reliefangleedge11880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11920 : a<11920
          ·
            exact List.all_eq_true.mp reliefangleedge11900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11960 : a<11960
        ·
          exact List.all_eq_true.mp reliefangleedge11940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11980 : a<11980
          ·
            exact List.all_eq_true.mp reliefangleedge11960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s12060 : a<12060
      ·
        by_cases s12020 : a<12020
        ·
          exact List.all_eq_true.mp reliefangleedge12000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12040 : a<12040
          ·
            exact List.all_eq_true.mp reliefangleedge12020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12100 : a<12100
        ·
          by_cases s12080 : a<12080
          ·
            exact List.all_eq_true.mp reliefangleedge12060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12120 : a<12120
          ·
            exact List.all_eq_true.mp reliefangleedge12100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s12280 : a<12280
    ·
      by_cases s12200 : a<12200
      ·
        by_cases s12160 : a<12160
        ·
          exact List.all_eq_true.mp reliefangleedge12140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12180 : a<12180
          ·
            exact List.all_eq_true.mp reliefangleedge12160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12240 : a<12240
        ·
          by_cases s12220 : a<12220
          ·
            exact List.all_eq_true.mp reliefangleedge12200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12260 : a<12260
          ·
            exact List.all_eq_true.mp reliefangleedge12240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s12340 : a<12340
      ·
        by_cases s12300 : a<12300
        ·
          exact List.all_eq_true.mp reliefangleedge12280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12320 : a<12320
          ·
            exact List.all_eq_true.mp reliefangleedge12300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12380 : a<12380
        ·
          by_cases s12360 : a<12360
          ·
            exact List.all_eq_true.mp reliefangleedge12340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12400 : a<12400
          ·
            exact List.all_eq_true.mp reliefangleedge12380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge12400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
