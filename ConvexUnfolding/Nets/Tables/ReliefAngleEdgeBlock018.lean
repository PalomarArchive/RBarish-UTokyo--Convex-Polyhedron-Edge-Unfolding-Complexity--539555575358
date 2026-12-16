module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge9720 : (List.range' 9720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9740 : (List.range' 9740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9760 : (List.range' 9760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9780 : (List.range' 9780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9800 : (List.range' 9800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9820 : (List.range' 9820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9840 : (List.range' 9840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9860 : (List.range' 9860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9880 : (List.range' 9880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9900 : (List.range' 9900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9920 : (List.range' 9920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9940 : (List.range' 9940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9960 : (List.range' 9960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9980 : (List.range' 9980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10000 : (List.range' 10000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10020 : (List.range' 10020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10040 : (List.range' 10040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10060 : (List.range' 10060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10080 : (List.range' 10080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10100 : (List.range' 10100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10120 : (List.range' 10120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10140 : (List.range' 10140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10160 : (List.range' 10160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10180 : (List.range' 10180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10200 : (List.range' 10200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10220 : (List.range' 10220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10240 : (List.range' 10240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge18 (a : Nat) (lo : 9720≤a) (hi : a<10260) : numericAngleCheck a=true := by
  by_cases s9980 : a<9980
  ·
    by_cases s9840 : a<9840
    ·
      by_cases s9780 : a<9780
      ·
        by_cases s9740 : a<9740
        ·
          exact List.all_eq_true.mp reliefangleedge9720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9760 : a<9760
          ·
            exact List.all_eq_true.mp reliefangleedge9740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9800 : a<9800
        ·
          exact List.all_eq_true.mp reliefangleedge9780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9820 : a<9820
          ·
            exact List.all_eq_true.mp reliefangleedge9800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s9900 : a<9900
      ·
        by_cases s9860 : a<9860
        ·
          exact List.all_eq_true.mp reliefangleedge9840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9880 : a<9880
          ·
            exact List.all_eq_true.mp reliefangleedge9860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9940 : a<9940
        ·
          by_cases s9920 : a<9920
          ·
            exact List.all_eq_true.mp reliefangleedge9900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9960 : a<9960
          ·
            exact List.all_eq_true.mp reliefangleedge9940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s10120 : a<10120
    ·
      by_cases s10040 : a<10040
      ·
        by_cases s10000 : a<10000
        ·
          exact List.all_eq_true.mp reliefangleedge9980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10020 : a<10020
          ·
            exact List.all_eq_true.mp reliefangleedge10000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10080 : a<10080
        ·
          by_cases s10060 : a<10060
          ·
            exact List.all_eq_true.mp reliefangleedge10040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10100 : a<10100
          ·
            exact List.all_eq_true.mp reliefangleedge10080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s10180 : a<10180
      ·
        by_cases s10140 : a<10140
        ·
          exact List.all_eq_true.mp reliefangleedge10120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10160 : a<10160
          ·
            exact List.all_eq_true.mp reliefangleedge10140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10220 : a<10220
        ·
          by_cases s10200 : a<10200
          ·
            exact List.all_eq_true.mp reliefangleedge10180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10240 : a<10240
          ·
            exact List.all_eq_true.mp reliefangleedge10220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
