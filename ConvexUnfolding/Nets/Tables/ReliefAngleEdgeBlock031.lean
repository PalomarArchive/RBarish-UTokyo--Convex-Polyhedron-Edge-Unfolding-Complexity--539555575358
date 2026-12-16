module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge16740 : (List.range' 16740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16760 : (List.range' 16760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16780 : (List.range' 16780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16800 : (List.range' 16800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16820 : (List.range' 16820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16840 : (List.range' 16840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16860 : (List.range' 16860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16880 : (List.range' 16880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16900 : (List.range' 16900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16920 : (List.range' 16920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16940 : (List.range' 16940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16960 : (List.range' 16960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16980 : (List.range' 16980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17000 : (List.range' 17000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17020 : (List.range' 17020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17040 : (List.range' 17040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17060 : (List.range' 17060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17080 : (List.range' 17080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17100 : (List.range' 17100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17120 : (List.range' 17120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17140 : (List.range' 17140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17160 : (List.range' 17160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17180 : (List.range' 17180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17200 : (List.range' 17200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17220 : (List.range' 17220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17240 : (List.range' 17240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17260 : (List.range' 17260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge31 (a : Nat) (lo : 16740≤a) (hi : a<17280) : numericAngleCheck a=true := by
  by_cases s17000 : a<17000
  ·
    by_cases s16860 : a<16860
    ·
      by_cases s16800 : a<16800
      ·
        by_cases s16760 : a<16760
        ·
          exact List.all_eq_true.mp reliefangleedge16740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16780 : a<16780
          ·
            exact List.all_eq_true.mp reliefangleedge16760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16820 : a<16820
        ·
          exact List.all_eq_true.mp reliefangleedge16800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16840 : a<16840
          ·
            exact List.all_eq_true.mp reliefangleedge16820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s16920 : a<16920
      ·
        by_cases s16880 : a<16880
        ·
          exact List.all_eq_true.mp reliefangleedge16860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16900 : a<16900
          ·
            exact List.all_eq_true.mp reliefangleedge16880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16960 : a<16960
        ·
          by_cases s16940 : a<16940
          ·
            exact List.all_eq_true.mp reliefangleedge16920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16980 : a<16980
          ·
            exact List.all_eq_true.mp reliefangleedge16960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s17140 : a<17140
    ·
      by_cases s17060 : a<17060
      ·
        by_cases s17020 : a<17020
        ·
          exact List.all_eq_true.mp reliefangleedge17000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17040 : a<17040
          ·
            exact List.all_eq_true.mp reliefangleedge17020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17100 : a<17100
        ·
          by_cases s17080 : a<17080
          ·
            exact List.all_eq_true.mp reliefangleedge17060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17120 : a<17120
          ·
            exact List.all_eq_true.mp reliefangleedge17100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s17200 : a<17200
      ·
        by_cases s17160 : a<17160
        ·
          exact List.all_eq_true.mp reliefangleedge17140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17180 : a<17180
          ·
            exact List.all_eq_true.mp reliefangleedge17160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17240 : a<17240
        ·
          by_cases s17220 : a<17220
          ·
            exact List.all_eq_true.mp reliefangleedge17200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17260 : a<17260
          ·
            exact List.all_eq_true.mp reliefangleedge17240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
