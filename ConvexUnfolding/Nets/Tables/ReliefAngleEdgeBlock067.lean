module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge36180 : (List.range' 36180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36200 : (List.range' 36200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36220 : (List.range' 36220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36240 : (List.range' 36240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36260 : (List.range' 36260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36280 : (List.range' 36280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36300 : (List.range' 36300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36320 : (List.range' 36320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36340 : (List.range' 36340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36360 : (List.range' 36360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36380 : (List.range' 36380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36400 : (List.range' 36400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36420 : (List.range' 36420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36440 : (List.range' 36440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36460 : (List.range' 36460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36480 : (List.range' 36480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36500 : (List.range' 36500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36520 : (List.range' 36520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36540 : (List.range' 36540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36560 : (List.range' 36560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36580 : (List.range' 36580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36600 : (List.range' 36600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36620 : (List.range' 36620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36640 : (List.range' 36640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36660 : (List.range' 36660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36680 : (List.range' 36680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36700 : (List.range' 36700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge67 (a : Nat) (lo : 36180≤a) (hi : a<36720) : numericAngleCheck a=true := by
  by_cases s36440 : a<36440
  ·
    by_cases s36300 : a<36300
    ·
      by_cases s36240 : a<36240
      ·
        by_cases s36200 : a<36200
        ·
          exact List.all_eq_true.mp reliefangleedge36180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36220 : a<36220
          ·
            exact List.all_eq_true.mp reliefangleedge36200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36260 : a<36260
        ·
          exact List.all_eq_true.mp reliefangleedge36240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36280 : a<36280
          ·
            exact List.all_eq_true.mp reliefangleedge36260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s36360 : a<36360
      ·
        by_cases s36320 : a<36320
        ·
          exact List.all_eq_true.mp reliefangleedge36300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36340 : a<36340
          ·
            exact List.all_eq_true.mp reliefangleedge36320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36400 : a<36400
        ·
          by_cases s36380 : a<36380
          ·
            exact List.all_eq_true.mp reliefangleedge36360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36420 : a<36420
          ·
            exact List.all_eq_true.mp reliefangleedge36400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s36580 : a<36580
    ·
      by_cases s36500 : a<36500
      ·
        by_cases s36460 : a<36460
        ·
          exact List.all_eq_true.mp reliefangleedge36440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36480 : a<36480
          ·
            exact List.all_eq_true.mp reliefangleedge36460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36540 : a<36540
        ·
          by_cases s36520 : a<36520
          ·
            exact List.all_eq_true.mp reliefangleedge36500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36560 : a<36560
          ·
            exact List.all_eq_true.mp reliefangleedge36540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s36640 : a<36640
      ·
        by_cases s36600 : a<36600
        ·
          exact List.all_eq_true.mp reliefangleedge36580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36620 : a<36620
          ·
            exact List.all_eq_true.mp reliefangleedge36600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36680 : a<36680
        ·
          by_cases s36660 : a<36660
          ·
            exact List.all_eq_true.mp reliefangleedge36640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36700 : a<36700
          ·
            exact List.all_eq_true.mp reliefangleedge36680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
