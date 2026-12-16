module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge26460 : (List.range' 26460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26480 : (List.range' 26480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26500 : (List.range' 26500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26520 : (List.range' 26520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26540 : (List.range' 26540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26560 : (List.range' 26560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26580 : (List.range' 26580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26600 : (List.range' 26600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26620 : (List.range' 26620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26640 : (List.range' 26640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26660 : (List.range' 26660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26680 : (List.range' 26680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26700 : (List.range' 26700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26720 : (List.range' 26720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26740 : (List.range' 26740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26760 : (List.range' 26760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26780 : (List.range' 26780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26800 : (List.range' 26800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26820 : (List.range' 26820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26840 : (List.range' 26840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26860 : (List.range' 26860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26880 : (List.range' 26880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26900 : (List.range' 26900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26920 : (List.range' 26920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26940 : (List.range' 26940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26960 : (List.range' 26960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26980 : (List.range' 26980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge49 (a : Nat) (lo : 26460≤a) (hi : a<27000) : numericAngleCheck a=true := by
  by_cases s26720 : a<26720
  ·
    by_cases s26580 : a<26580
    ·
      by_cases s26520 : a<26520
      ·
        by_cases s26480 : a<26480
        ·
          exact List.all_eq_true.mp reliefangleedge26460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26500 : a<26500
          ·
            exact List.all_eq_true.mp reliefangleedge26480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26540 : a<26540
        ·
          exact List.all_eq_true.mp reliefangleedge26520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26560 : a<26560
          ·
            exact List.all_eq_true.mp reliefangleedge26540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26640 : a<26640
      ·
        by_cases s26600 : a<26600
        ·
          exact List.all_eq_true.mp reliefangleedge26580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26620 : a<26620
          ·
            exact List.all_eq_true.mp reliefangleedge26600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26680 : a<26680
        ·
          by_cases s26660 : a<26660
          ·
            exact List.all_eq_true.mp reliefangleedge26640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26700 : a<26700
          ·
            exact List.all_eq_true.mp reliefangleedge26680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26860 : a<26860
    ·
      by_cases s26780 : a<26780
      ·
        by_cases s26740 : a<26740
        ·
          exact List.all_eq_true.mp reliefangleedge26720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26760 : a<26760
          ·
            exact List.all_eq_true.mp reliefangleedge26740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26820 : a<26820
        ·
          by_cases s26800 : a<26800
          ·
            exact List.all_eq_true.mp reliefangleedge26780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26840 : a<26840
          ·
            exact List.all_eq_true.mp reliefangleedge26820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26920 : a<26920
      ·
        by_cases s26880 : a<26880
        ·
          exact List.all_eq_true.mp reliefangleedge26860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26900 : a<26900
          ·
            exact List.all_eq_true.mp reliefangleedge26880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26960 : a<26960
        ·
          by_cases s26940 : a<26940
          ·
            exact List.all_eq_true.mp reliefangleedge26920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26980 : a<26980
          ·
            exact List.all_eq_true.mp reliefangleedge26960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
