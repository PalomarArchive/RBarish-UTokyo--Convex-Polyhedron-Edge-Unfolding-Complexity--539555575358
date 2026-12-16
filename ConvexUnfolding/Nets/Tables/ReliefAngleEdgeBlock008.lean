module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge4320 : (List.range' 4320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4340 : (List.range' 4340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4360 : (List.range' 4360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4380 : (List.range' 4380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4400 : (List.range' 4400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4420 : (List.range' 4420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4440 : (List.range' 4440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4460 : (List.range' 4460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4480 : (List.range' 4480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4500 : (List.range' 4500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4520 : (List.range' 4520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4540 : (List.range' 4540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4560 : (List.range' 4560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4580 : (List.range' 4580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4600 : (List.range' 4600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4620 : (List.range' 4620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4640 : (List.range' 4640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4660 : (List.range' 4660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4680 : (List.range' 4680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4700 : (List.range' 4700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4720 : (List.range' 4720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4740 : (List.range' 4740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4760 : (List.range' 4760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4780 : (List.range' 4780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4800 : (List.range' 4800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4820 : (List.range' 4820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4840 : (List.range' 4840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge8 (a : Nat) (lo : 4320≤a) (hi : a<4860) : numericAngleCheck a=true := by
  by_cases s4580 : a<4580
  ·
    by_cases s4440 : a<4440
    ·
      by_cases s4380 : a<4380
      ·
        by_cases s4340 : a<4340
        ·
          exact List.all_eq_true.mp reliefangleedge4320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4360 : a<4360
          ·
            exact List.all_eq_true.mp reliefangleedge4340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4400 : a<4400
        ·
          exact List.all_eq_true.mp reliefangleedge4380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4420 : a<4420
          ·
            exact List.all_eq_true.mp reliefangleedge4400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4500 : a<4500
      ·
        by_cases s4460 : a<4460
        ·
          exact List.all_eq_true.mp reliefangleedge4440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4480 : a<4480
          ·
            exact List.all_eq_true.mp reliefangleedge4460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4540 : a<4540
        ·
          by_cases s4520 : a<4520
          ·
            exact List.all_eq_true.mp reliefangleedge4500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4560 : a<4560
          ·
            exact List.all_eq_true.mp reliefangleedge4540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4720 : a<4720
    ·
      by_cases s4640 : a<4640
      ·
        by_cases s4600 : a<4600
        ·
          exact List.all_eq_true.mp reliefangleedge4580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4620 : a<4620
          ·
            exact List.all_eq_true.mp reliefangleedge4600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4680 : a<4680
        ·
          by_cases s4660 : a<4660
          ·
            exact List.all_eq_true.mp reliefangleedge4640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4700 : a<4700
          ·
            exact List.all_eq_true.mp reliefangleedge4680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4780 : a<4780
      ·
        by_cases s4740 : a<4740
        ·
          exact List.all_eq_true.mp reliefangleedge4720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4760 : a<4760
          ·
            exact List.all_eq_true.mp reliefangleedge4740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4820 : a<4820
        ·
          by_cases s4800 : a<4800
          ·
            exact List.all_eq_true.mp reliefangleedge4780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4840 : a<4840
          ·
            exact List.all_eq_true.mp reliefangleedge4820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
