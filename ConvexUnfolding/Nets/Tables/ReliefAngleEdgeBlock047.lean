module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge25380 : (List.range' 25380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25400 : (List.range' 25400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25420 : (List.range' 25420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25440 : (List.range' 25440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25460 : (List.range' 25460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25480 : (List.range' 25480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25500 : (List.range' 25500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25520 : (List.range' 25520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25540 : (List.range' 25540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25560 : (List.range' 25560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25580 : (List.range' 25580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25600 : (List.range' 25600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25620 : (List.range' 25620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25640 : (List.range' 25640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25660 : (List.range' 25660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25680 : (List.range' 25680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25700 : (List.range' 25700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25720 : (List.range' 25720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25740 : (List.range' 25740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25760 : (List.range' 25760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25780 : (List.range' 25780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25800 : (List.range' 25800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25820 : (List.range' 25820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25840 : (List.range' 25840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25860 : (List.range' 25860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25880 : (List.range' 25880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25900 : (List.range' 25900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge47 (a : Nat) (lo : 25380≤a) (hi : a<25920) : numericAngleCheck a=true := by
  by_cases s25640 : a<25640
  ·
    by_cases s25500 : a<25500
    ·
      by_cases s25440 : a<25440
      ·
        by_cases s25400 : a<25400
        ·
          exact List.all_eq_true.mp reliefangleedge25380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25420 : a<25420
          ·
            exact List.all_eq_true.mp reliefangleedge25400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25460 : a<25460
        ·
          exact List.all_eq_true.mp reliefangleedge25440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25480 : a<25480
          ·
            exact List.all_eq_true.mp reliefangleedge25460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25560 : a<25560
      ·
        by_cases s25520 : a<25520
        ·
          exact List.all_eq_true.mp reliefangleedge25500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25540 : a<25540
          ·
            exact List.all_eq_true.mp reliefangleedge25520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25600 : a<25600
        ·
          by_cases s25580 : a<25580
          ·
            exact List.all_eq_true.mp reliefangleedge25560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25620 : a<25620
          ·
            exact List.all_eq_true.mp reliefangleedge25600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25780 : a<25780
    ·
      by_cases s25700 : a<25700
      ·
        by_cases s25660 : a<25660
        ·
          exact List.all_eq_true.mp reliefangleedge25640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25680 : a<25680
          ·
            exact List.all_eq_true.mp reliefangleedge25660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25740 : a<25740
        ·
          by_cases s25720 : a<25720
          ·
            exact List.all_eq_true.mp reliefangleedge25700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25760 : a<25760
          ·
            exact List.all_eq_true.mp reliefangleedge25740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25840 : a<25840
      ·
        by_cases s25800 : a<25800
        ·
          exact List.all_eq_true.mp reliefangleedge25780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25820 : a<25820
          ·
            exact List.all_eq_true.mp reliefangleedge25800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25880 : a<25880
        ·
          by_cases s25860 : a<25860
          ·
            exact List.all_eq_true.mp reliefangleedge25840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25900 : a<25900
          ·
            exact List.all_eq_true.mp reliefangleedge25880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
