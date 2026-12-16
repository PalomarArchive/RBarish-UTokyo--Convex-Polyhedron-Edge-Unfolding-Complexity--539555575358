module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge10800 : (List.range' 10800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10820 : (List.range' 10820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10840 : (List.range' 10840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10860 : (List.range' 10860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10880 : (List.range' 10880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10900 : (List.range' 10900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10920 : (List.range' 10920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10940 : (List.range' 10940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10960 : (List.range' 10960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge10980 : (List.range' 10980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11000 : (List.range' 11000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11020 : (List.range' 11020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11040 : (List.range' 11040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11060 : (List.range' 11060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11080 : (List.range' 11080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11100 : (List.range' 11100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11120 : (List.range' 11120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11140 : (List.range' 11140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11160 : (List.range' 11160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11180 : (List.range' 11180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11200 : (List.range' 11200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11220 : (List.range' 11220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11240 : (List.range' 11240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11260 : (List.range' 11260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11280 : (List.range' 11280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11300 : (List.range' 11300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge11320 : (List.range' 11320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge20 (a : Nat) (lo : 10800≤a) (hi : a<11340) : numericAngleCheck a=true := by
  by_cases s11060 : a<11060
  ·
    by_cases s10920 : a<10920
    ·
      by_cases s10860 : a<10860
      ·
        by_cases s10820 : a<10820
        ·
          exact List.all_eq_true.mp reliefangleedge10800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10840 : a<10840
          ·
            exact List.all_eq_true.mp reliefangleedge10820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10880 : a<10880
        ·
          exact List.all_eq_true.mp reliefangleedge10860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10900 : a<10900
          ·
            exact List.all_eq_true.mp reliefangleedge10880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s10980 : a<10980
      ·
        by_cases s10940 : a<10940
        ·
          exact List.all_eq_true.mp reliefangleedge10920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10960 : a<10960
          ·
            exact List.all_eq_true.mp reliefangleedge10940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge10960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11020 : a<11020
        ·
          by_cases s11000 : a<11000
          ·
            exact List.all_eq_true.mp reliefangleedge10980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11040 : a<11040
          ·
            exact List.all_eq_true.mp reliefangleedge11020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s11200 : a<11200
    ·
      by_cases s11120 : a<11120
      ·
        by_cases s11080 : a<11080
        ·
          exact List.all_eq_true.mp reliefangleedge11060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11100 : a<11100
          ·
            exact List.all_eq_true.mp reliefangleedge11080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11160 : a<11160
        ·
          by_cases s11140 : a<11140
          ·
            exact List.all_eq_true.mp reliefangleedge11120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11180 : a<11180
          ·
            exact List.all_eq_true.mp reliefangleedge11160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s11260 : a<11260
      ·
        by_cases s11220 : a<11220
        ·
          exact List.all_eq_true.mp reliefangleedge11200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11240 : a<11240
          ·
            exact List.all_eq_true.mp reliefangleedge11220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11300 : a<11300
        ·
          by_cases s11280 : a<11280
          ·
            exact List.all_eq_true.mp reliefangleedge11260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11320 : a<11320
          ·
            exact List.all_eq_true.mp reliefangleedge11300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge11320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
