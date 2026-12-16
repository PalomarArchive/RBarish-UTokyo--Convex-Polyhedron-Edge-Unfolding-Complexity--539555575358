module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge19440 : (List.range' 19440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19460 : (List.range' 19460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19480 : (List.range' 19480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19500 : (List.range' 19500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19520 : (List.range' 19520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19540 : (List.range' 19540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19560 : (List.range' 19560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19580 : (List.range' 19580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19600 : (List.range' 19600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19620 : (List.range' 19620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19640 : (List.range' 19640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19660 : (List.range' 19660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19680 : (List.range' 19680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19700 : (List.range' 19700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19720 : (List.range' 19720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19740 : (List.range' 19740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19760 : (List.range' 19760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19780 : (List.range' 19780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19800 : (List.range' 19800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19820 : (List.range' 19820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19840 : (List.range' 19840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19860 : (List.range' 19860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19880 : (List.range' 19880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19900 : (List.range' 19900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19920 : (List.range' 19920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19940 : (List.range' 19940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19960 : (List.range' 19960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge36 (a : Nat) (lo : 19440≤a) (hi : a<19980) : numericAngleCheck a=true := by
  by_cases s19700 : a<19700
  ·
    by_cases s19560 : a<19560
    ·
      by_cases s19500 : a<19500
      ·
        by_cases s19460 : a<19460
        ·
          exact List.all_eq_true.mp reliefangleedge19440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19480 : a<19480
          ·
            exact List.all_eq_true.mp reliefangleedge19460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19520 : a<19520
        ·
          exact List.all_eq_true.mp reliefangleedge19500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19540 : a<19540
          ·
            exact List.all_eq_true.mp reliefangleedge19520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19620 : a<19620
      ·
        by_cases s19580 : a<19580
        ·
          exact List.all_eq_true.mp reliefangleedge19560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19600 : a<19600
          ·
            exact List.all_eq_true.mp reliefangleedge19580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19660 : a<19660
        ·
          by_cases s19640 : a<19640
          ·
            exact List.all_eq_true.mp reliefangleedge19620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19680 : a<19680
          ·
            exact List.all_eq_true.mp reliefangleedge19660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s19840 : a<19840
    ·
      by_cases s19760 : a<19760
      ·
        by_cases s19720 : a<19720
        ·
          exact List.all_eq_true.mp reliefangleedge19700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19740 : a<19740
          ·
            exact List.all_eq_true.mp reliefangleedge19720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19800 : a<19800
        ·
          by_cases s19780 : a<19780
          ·
            exact List.all_eq_true.mp reliefangleedge19760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19820 : a<19820
          ·
            exact List.all_eq_true.mp reliefangleedge19800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19900 : a<19900
      ·
        by_cases s19860 : a<19860
        ·
          exact List.all_eq_true.mp reliefangleedge19840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19880 : a<19880
          ·
            exact List.all_eq_true.mp reliefangleedge19860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19940 : a<19940
        ·
          by_cases s19920 : a<19920
          ·
            exact List.all_eq_true.mp reliefangleedge19900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19960 : a<19960
          ·
            exact List.all_eq_true.mp reliefangleedge19940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
