module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge32400 : (List.range' 32400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32420 : (List.range' 32420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32440 : (List.range' 32440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32460 : (List.range' 32460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32480 : (List.range' 32480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32500 : (List.range' 32500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32520 : (List.range' 32520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32540 : (List.range' 32540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32560 : (List.range' 32560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32580 : (List.range' 32580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32600 : (List.range' 32600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32620 : (List.range' 32620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32640 : (List.range' 32640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32660 : (List.range' 32660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32680 : (List.range' 32680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32700 : (List.range' 32700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32720 : (List.range' 32720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32740 : (List.range' 32740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32760 : (List.range' 32760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32780 : (List.range' 32780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32800 : (List.range' 32800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32820 : (List.range' 32820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32840 : (List.range' 32840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32860 : (List.range' 32860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32880 : (List.range' 32880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32900 : (List.range' 32900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32920 : (List.range' 32920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge60 (a : Nat) (lo : 32400≤a) (hi : a<32940) : numericAngleCheck a=true := by
  by_cases s32660 : a<32660
  ·
    by_cases s32520 : a<32520
    ·
      by_cases s32460 : a<32460
      ·
        by_cases s32420 : a<32420
        ·
          exact List.all_eq_true.mp reliefangleedge32400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32440 : a<32440
          ·
            exact List.all_eq_true.mp reliefangleedge32420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32480 : a<32480
        ·
          exact List.all_eq_true.mp reliefangleedge32460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32500 : a<32500
          ·
            exact List.all_eq_true.mp reliefangleedge32480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32580 : a<32580
      ·
        by_cases s32540 : a<32540
        ·
          exact List.all_eq_true.mp reliefangleedge32520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32560 : a<32560
          ·
            exact List.all_eq_true.mp reliefangleedge32540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32620 : a<32620
        ·
          by_cases s32600 : a<32600
          ·
            exact List.all_eq_true.mp reliefangleedge32580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32640 : a<32640
          ·
            exact List.all_eq_true.mp reliefangleedge32620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32800 : a<32800
    ·
      by_cases s32720 : a<32720
      ·
        by_cases s32680 : a<32680
        ·
          exact List.all_eq_true.mp reliefangleedge32660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32700 : a<32700
          ·
            exact List.all_eq_true.mp reliefangleedge32680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32760 : a<32760
        ·
          by_cases s32740 : a<32740
          ·
            exact List.all_eq_true.mp reliefangleedge32720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32780 : a<32780
          ·
            exact List.all_eq_true.mp reliefangleedge32760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32860 : a<32860
      ·
        by_cases s32820 : a<32820
        ·
          exact List.all_eq_true.mp reliefangleedge32800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32840 : a<32840
          ·
            exact List.all_eq_true.mp reliefangleedge32820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32900 : a<32900
        ·
          by_cases s32880 : a<32880
          ·
            exact List.all_eq_true.mp reliefangleedge32860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32920 : a<32920
          ·
            exact List.all_eq_true.mp reliefangleedge32900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
