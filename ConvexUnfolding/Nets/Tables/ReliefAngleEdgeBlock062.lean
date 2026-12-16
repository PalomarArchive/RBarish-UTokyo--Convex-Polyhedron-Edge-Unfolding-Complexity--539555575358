module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge33480 : (List.range' 33480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33500 : (List.range' 33500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33520 : (List.range' 33520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33540 : (List.range' 33540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33560 : (List.range' 33560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33580 : (List.range' 33580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33600 : (List.range' 33600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33620 : (List.range' 33620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33640 : (List.range' 33640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33660 : (List.range' 33660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33680 : (List.range' 33680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33700 : (List.range' 33700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33720 : (List.range' 33720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33740 : (List.range' 33740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33760 : (List.range' 33760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33780 : (List.range' 33780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33800 : (List.range' 33800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33820 : (List.range' 33820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33840 : (List.range' 33840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33860 : (List.range' 33860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33880 : (List.range' 33880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33900 : (List.range' 33900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33920 : (List.range' 33920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33940 : (List.range' 33940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33960 : (List.range' 33960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge33980 : (List.range' 33980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge34000 : (List.range' 34000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge62 (a : Nat) (lo : 33480≤a) (hi : a<34020) : numericAngleCheck a=true := by
  by_cases s33740 : a<33740
  ·
    by_cases s33600 : a<33600
    ·
      by_cases s33540 : a<33540
      ·
        by_cases s33500 : a<33500
        ·
          exact List.all_eq_true.mp reliefangleedge33480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33520 : a<33520
          ·
            exact List.all_eq_true.mp reliefangleedge33500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33560 : a<33560
        ·
          exact List.all_eq_true.mp reliefangleedge33540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33580 : a<33580
          ·
            exact List.all_eq_true.mp reliefangleedge33560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33660 : a<33660
      ·
        by_cases s33620 : a<33620
        ·
          exact List.all_eq_true.mp reliefangleedge33600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33640 : a<33640
          ·
            exact List.all_eq_true.mp reliefangleedge33620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33700 : a<33700
        ·
          by_cases s33680 : a<33680
          ·
            exact List.all_eq_true.mp reliefangleedge33660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33720 : a<33720
          ·
            exact List.all_eq_true.mp reliefangleedge33700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33880 : a<33880
    ·
      by_cases s33800 : a<33800
      ·
        by_cases s33760 : a<33760
        ·
          exact List.all_eq_true.mp reliefangleedge33740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33780 : a<33780
          ·
            exact List.all_eq_true.mp reliefangleedge33760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33840 : a<33840
        ·
          by_cases s33820 : a<33820
          ·
            exact List.all_eq_true.mp reliefangleedge33800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33860 : a<33860
          ·
            exact List.all_eq_true.mp reliefangleedge33840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33940 : a<33940
      ·
        by_cases s33900 : a<33900
        ·
          exact List.all_eq_true.mp reliefangleedge33880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33920 : a<33920
          ·
            exact List.all_eq_true.mp reliefangleedge33900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33980 : a<33980
        ·
          by_cases s33960 : a<33960
          ·
            exact List.all_eq_true.mp reliefangleedge33940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge33960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34000 : a<34000
          ·
            exact List.all_eq_true.mp reliefangleedge33980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge34000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
