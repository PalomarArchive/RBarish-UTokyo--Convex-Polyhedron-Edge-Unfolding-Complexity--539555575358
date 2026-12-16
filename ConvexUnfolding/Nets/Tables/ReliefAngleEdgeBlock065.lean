module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge35100 : (List.range' 35100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35120 : (List.range' 35120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35140 : (List.range' 35140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35160 : (List.range' 35160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35180 : (List.range' 35180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35200 : (List.range' 35200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35220 : (List.range' 35220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35240 : (List.range' 35240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35260 : (List.range' 35260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35280 : (List.range' 35280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35300 : (List.range' 35300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35320 : (List.range' 35320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35340 : (List.range' 35340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35360 : (List.range' 35360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35380 : (List.range' 35380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35400 : (List.range' 35400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35420 : (List.range' 35420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35440 : (List.range' 35440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35460 : (List.range' 35460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35480 : (List.range' 35480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35500 : (List.range' 35500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35520 : (List.range' 35520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35540 : (List.range' 35540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35560 : (List.range' 35560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35580 : (List.range' 35580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35600 : (List.range' 35600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35620 : (List.range' 35620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge65 (a : Nat) (lo : 35100≤a) (hi : a<35640) : numericAngleCheck a=true := by
  by_cases s35360 : a<35360
  ·
    by_cases s35220 : a<35220
    ·
      by_cases s35160 : a<35160
      ·
        by_cases s35120 : a<35120
        ·
          exact List.all_eq_true.mp reliefangleedge35100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35140 : a<35140
          ·
            exact List.all_eq_true.mp reliefangleedge35120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35180 : a<35180
        ·
          exact List.all_eq_true.mp reliefangleedge35160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35200 : a<35200
          ·
            exact List.all_eq_true.mp reliefangleedge35180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s35280 : a<35280
      ·
        by_cases s35240 : a<35240
        ·
          exact List.all_eq_true.mp reliefangleedge35220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35260 : a<35260
          ·
            exact List.all_eq_true.mp reliefangleedge35240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35320 : a<35320
        ·
          by_cases s35300 : a<35300
          ·
            exact List.all_eq_true.mp reliefangleedge35280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35340 : a<35340
          ·
            exact List.all_eq_true.mp reliefangleedge35320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s35500 : a<35500
    ·
      by_cases s35420 : a<35420
      ·
        by_cases s35380 : a<35380
        ·
          exact List.all_eq_true.mp reliefangleedge35360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35400 : a<35400
          ·
            exact List.all_eq_true.mp reliefangleedge35380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35460 : a<35460
        ·
          by_cases s35440 : a<35440
          ·
            exact List.all_eq_true.mp reliefangleedge35420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35480 : a<35480
          ·
            exact List.all_eq_true.mp reliefangleedge35460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s35560 : a<35560
      ·
        by_cases s35520 : a<35520
        ·
          exact List.all_eq_true.mp reliefangleedge35500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35540 : a<35540
          ·
            exact List.all_eq_true.mp reliefangleedge35520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35600 : a<35600
        ·
          by_cases s35580 : a<35580
          ·
            exact List.all_eq_true.mp reliefangleedge35560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35620 : a<35620
          ·
            exact List.all_eq_true.mp reliefangleedge35600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
