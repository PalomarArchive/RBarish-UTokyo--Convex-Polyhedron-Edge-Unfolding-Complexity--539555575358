module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge29160 : (List.range' 29160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29180 : (List.range' 29180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29200 : (List.range' 29200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29220 : (List.range' 29220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29240 : (List.range' 29240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29260 : (List.range' 29260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29280 : (List.range' 29280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29300 : (List.range' 29300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29320 : (List.range' 29320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29340 : (List.range' 29340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29360 : (List.range' 29360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29380 : (List.range' 29380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29400 : (List.range' 29400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29420 : (List.range' 29420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29440 : (List.range' 29440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29460 : (List.range' 29460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29480 : (List.range' 29480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29500 : (List.range' 29500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29520 : (List.range' 29520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29540 : (List.range' 29540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29560 : (List.range' 29560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29580 : (List.range' 29580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29600 : (List.range' 29600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29620 : (List.range' 29620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29640 : (List.range' 29640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29660 : (List.range' 29660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29680 : (List.range' 29680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge54 (a : Nat) (lo : 29160≤a) (hi : a<29700) : numericAngleCheck a=true := by
  by_cases s29420 : a<29420
  ·
    by_cases s29280 : a<29280
    ·
      by_cases s29220 : a<29220
      ·
        by_cases s29180 : a<29180
        ·
          exact List.all_eq_true.mp reliefangleedge29160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29200 : a<29200
          ·
            exact List.all_eq_true.mp reliefangleedge29180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29240 : a<29240
        ·
          exact List.all_eq_true.mp reliefangleedge29220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29260 : a<29260
          ·
            exact List.all_eq_true.mp reliefangleedge29240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s29340 : a<29340
      ·
        by_cases s29300 : a<29300
        ·
          exact List.all_eq_true.mp reliefangleedge29280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29320 : a<29320
          ·
            exact List.all_eq_true.mp reliefangleedge29300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29380 : a<29380
        ·
          by_cases s29360 : a<29360
          ·
            exact List.all_eq_true.mp reliefangleedge29340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29400 : a<29400
          ·
            exact List.all_eq_true.mp reliefangleedge29380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s29560 : a<29560
    ·
      by_cases s29480 : a<29480
      ·
        by_cases s29440 : a<29440
        ·
          exact List.all_eq_true.mp reliefangleedge29420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29460 : a<29460
          ·
            exact List.all_eq_true.mp reliefangleedge29440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29520 : a<29520
        ·
          by_cases s29500 : a<29500
          ·
            exact List.all_eq_true.mp reliefangleedge29480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29540 : a<29540
          ·
            exact List.all_eq_true.mp reliefangleedge29520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s29620 : a<29620
      ·
        by_cases s29580 : a<29580
        ·
          exact List.all_eq_true.mp reliefangleedge29560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29600 : a<29600
          ·
            exact List.all_eq_true.mp reliefangleedge29580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29660 : a<29660
        ·
          by_cases s29640 : a<29640
          ·
            exact List.all_eq_true.mp reliefangleedge29620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29680 : a<29680
          ·
            exact List.all_eq_true.mp reliefangleedge29660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
