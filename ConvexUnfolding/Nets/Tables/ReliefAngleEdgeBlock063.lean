module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge34020 : (List.range' 34020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34040 : (List.range' 34040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34060 : (List.range' 34060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34080 : (List.range' 34080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34100 : (List.range' 34100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34120 : (List.range' 34120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34140 : (List.range' 34140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34160 : (List.range' 34160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34180 : (List.range' 34180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34200 : (List.range' 34200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34220 : (List.range' 34220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34240 : (List.range' 34240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34260 : (List.range' 34260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34280 : (List.range' 34280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34300 : (List.range' 34300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34320 : (List.range' 34320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34340 : (List.range' 34340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34360 : (List.range' 34360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34380 : (List.range' 34380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34400 : (List.range' 34400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34420 : (List.range' 34420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34440 : (List.range' 34440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34460 : (List.range' 34460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34480 : (List.range' 34480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34500 : (List.range' 34500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34520 : (List.range' 34520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34540 : (List.range' 34540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge63 (a : Nat) (lo : 34020≤a) (hi : a<34560) : numericAngleCheck a=true := by
  by_cases s34280 : a<34280
  ·
    by_cases s34140 : a<34140
    ·
      by_cases s34080 : a<34080
      ·
        by_cases s34040 : a<34040
        ·
          exact List.all_eq_true.mp reliefangleedge34020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34060 : a<34060
          ·
            exact List.all_eq_true.mp reliefangleedge34040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34100 : a<34100
        ·
          exact List.all_eq_true.mp reliefangleedge34080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34120 : a<34120
          ·
            exact List.all_eq_true.mp reliefangleedge34100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s34200 : a<34200
      ·
        by_cases s34160 : a<34160
        ·
          exact List.all_eq_true.mp reliefangleedge34140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34180 : a<34180
          ·
            exact List.all_eq_true.mp reliefangleedge34160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34240 : a<34240
        ·
          by_cases s34220 : a<34220
          ·
            exact List.all_eq_true.mp reliefangleedge34200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34260 : a<34260
          ·
            exact List.all_eq_true.mp reliefangleedge34240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s34420 : a<34420
    ·
      by_cases s34340 : a<34340
      ·
        by_cases s34300 : a<34300
        ·
          exact List.all_eq_true.mp reliefangleedge34280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34320 : a<34320
          ·
            exact List.all_eq_true.mp reliefangleedge34300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34380 : a<34380
        ·
          by_cases s34360 : a<34360
          ·
            exact List.all_eq_true.mp reliefangleedge34340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34400 : a<34400
          ·
            exact List.all_eq_true.mp reliefangleedge34380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s34480 : a<34480
      ·
        by_cases s34440 : a<34440
        ·
          exact List.all_eq_true.mp reliefangleedge34420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34460 : a<34460
          ·
            exact List.all_eq_true.mp reliefangleedge34440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34520 : a<34520
        ·
          by_cases s34500 : a<34500
          ·
            exact List.all_eq_true.mp reliefangleedge34480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34540 : a<34540
          ·
            exact List.all_eq_true.mp reliefangleedge34520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
