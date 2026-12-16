module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge11340 : (List.range' 11340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11360 : (List.range' 11360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11380 : (List.range' 11380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11400 : (List.range' 11400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11420 : (List.range' 11420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11440 : (List.range' 11440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11460 : (List.range' 11460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11480 : (List.range' 11480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11500 : (List.range' 11500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11520 : (List.range' 11520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11540 : (List.range' 11540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11560 : (List.range' 11560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11580 : (List.range' 11580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11600 : (List.range' 11600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11620 : (List.range' 11620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11640 : (List.range' 11640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11660 : (List.range' 11660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11680 : (List.range' 11680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11700 : (List.range' 11700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11720 : (List.range' 11720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11740 : (List.range' 11740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11760 : (List.range' 11760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11780 : (List.range' 11780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11800 : (List.range' 11800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11820 : (List.range' 11820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11840 : (List.range' 11840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11860 : (List.range' 11860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge21 (a : Nat) (lo : 11340≤a) (hi : a<11880) : numericAngleCheck a=true := by
  by_cases s11600 : a<11600
  ·
    by_cases s11460 : a<11460
    ·
      by_cases s11400 : a<11400
      ·
        by_cases s11360 : a<11360
        ·
          exact List.all_eq_true.mp reliefangleedge11340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11380 : a<11380
          ·
            exact List.all_eq_true.mp reliefangleedge11360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11420 : a<11420
        ·
          exact List.all_eq_true.mp reliefangleedge11400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11440 : a<11440
          ·
            exact List.all_eq_true.mp reliefangleedge11420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s11520 : a<11520
      ·
        by_cases s11480 : a<11480
        ·
          exact List.all_eq_true.mp reliefangleedge11460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11500 : a<11500
          ·
            exact List.all_eq_true.mp reliefangleedge11480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11560 : a<11560
        ·
          by_cases s11540 : a<11540
          ·
            exact List.all_eq_true.mp reliefangleedge11520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11580 : a<11580
          ·
            exact List.all_eq_true.mp reliefangleedge11560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s11740 : a<11740
    ·
      by_cases s11660 : a<11660
      ·
        by_cases s11620 : a<11620
        ·
          exact List.all_eq_true.mp reliefangleedge11600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11640 : a<11640
          ·
            exact List.all_eq_true.mp reliefangleedge11620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11700 : a<11700
        ·
          by_cases s11680 : a<11680
          ·
            exact List.all_eq_true.mp reliefangleedge11660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11720 : a<11720
          ·
            exact List.all_eq_true.mp reliefangleedge11700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s11800 : a<11800
      ·
        by_cases s11760 : a<11760
        ·
          exact List.all_eq_true.mp reliefangleedge11740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11780 : a<11780
          ·
            exact List.all_eq_true.mp reliefangleedge11760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11840 : a<11840
        ·
          by_cases s11820 : a<11820
          ·
            exact List.all_eq_true.mp reliefangleedge11800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11860 : a<11860
          ·
            exact List.all_eq_true.mp reliefangleedge11840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
