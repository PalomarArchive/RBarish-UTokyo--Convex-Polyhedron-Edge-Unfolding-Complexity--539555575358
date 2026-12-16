module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge32940 : (List.range' 32940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32960 : (List.range' 32960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32980 : (List.range' 32980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33000 : (List.range' 33000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33020 : (List.range' 33020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33040 : (List.range' 33040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33060 : (List.range' 33060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33080 : (List.range' 33080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33100 : (List.range' 33100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33120 : (List.range' 33120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33140 : (List.range' 33140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33160 : (List.range' 33160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33180 : (List.range' 33180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33200 : (List.range' 33200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33220 : (List.range' 33220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33240 : (List.range' 33240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33260 : (List.range' 33260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33280 : (List.range' 33280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33300 : (List.range' 33300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33320 : (List.range' 33320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33340 : (List.range' 33340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33360 : (List.range' 33360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33380 : (List.range' 33380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33400 : (List.range' 33400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33420 : (List.range' 33420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33440 : (List.range' 33440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33460 : (List.range' 33460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge61 (a : Nat) (lo : 32940≤a) (hi : a<33480) : numericAngleCheck a=true := by
  by_cases s33200 : a<33200
  ·
    by_cases s33060 : a<33060
    ·
      by_cases s33000 : a<33000
      ·
        by_cases s32960 : a<32960
        ·
          exact List.all_eq_true.mp reliefangleedge32940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32980 : a<32980
          ·
            exact List.all_eq_true.mp reliefangleedge32960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33020 : a<33020
        ·
          exact List.all_eq_true.mp reliefangleedge33000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33040 : a<33040
          ·
            exact List.all_eq_true.mp reliefangleedge33020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33120 : a<33120
      ·
        by_cases s33080 : a<33080
        ·
          exact List.all_eq_true.mp reliefangleedge33060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33100 : a<33100
          ·
            exact List.all_eq_true.mp reliefangleedge33080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33160 : a<33160
        ·
          by_cases s33140 : a<33140
          ·
            exact List.all_eq_true.mp reliefangleedge33120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33180 : a<33180
          ·
            exact List.all_eq_true.mp reliefangleedge33160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33340 : a<33340
    ·
      by_cases s33260 : a<33260
      ·
        by_cases s33220 : a<33220
        ·
          exact List.all_eq_true.mp reliefangleedge33200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33240 : a<33240
          ·
            exact List.all_eq_true.mp reliefangleedge33220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33300 : a<33300
        ·
          by_cases s33280 : a<33280
          ·
            exact List.all_eq_true.mp reliefangleedge33260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33320 : a<33320
          ·
            exact List.all_eq_true.mp reliefangleedge33300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33400 : a<33400
      ·
        by_cases s33360 : a<33360
        ·
          exact List.all_eq_true.mp reliefangleedge33340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33380 : a<33380
          ·
            exact List.all_eq_true.mp reliefangleedge33360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33440 : a<33440
        ·
          by_cases s33420 : a<33420
          ·
            exact List.all_eq_true.mp reliefangleedge33400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33460 : a<33460
          ·
            exact List.all_eq_true.mp reliefangleedge33440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
