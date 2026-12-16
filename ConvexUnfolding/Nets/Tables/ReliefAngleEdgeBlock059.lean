module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge31860 : (List.range' 31860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31880 : (List.range' 31880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31900 : (List.range' 31900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31920 : (List.range' 31920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31940 : (List.range' 31940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31960 : (List.range' 31960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31980 : (List.range' 31980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32000 : (List.range' 32000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32020 : (List.range' 32020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32040 : (List.range' 32040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32060 : (List.range' 32060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32080 : (List.range' 32080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32100 : (List.range' 32100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32120 : (List.range' 32120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32140 : (List.range' 32140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32160 : (List.range' 32160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32180 : (List.range' 32180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32200 : (List.range' 32200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32220 : (List.range' 32220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32240 : (List.range' 32240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32260 : (List.range' 32260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32280 : (List.range' 32280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32300 : (List.range' 32300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32320 : (List.range' 32320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32340 : (List.range' 32340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32360 : (List.range' 32360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge32380 : (List.range' 32380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge59 (a : Nat) (lo : 31860≤a) (hi : a<32400) : numericAngleCheck a=true := by
  by_cases s32120 : a<32120
  ·
    by_cases s31980 : a<31980
    ·
      by_cases s31920 : a<31920
      ·
        by_cases s31880 : a<31880
        ·
          exact List.all_eq_true.mp reliefangleedge31860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31900 : a<31900
          ·
            exact List.all_eq_true.mp reliefangleedge31880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31940 : a<31940
        ·
          exact List.all_eq_true.mp reliefangleedge31920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31960 : a<31960
          ·
            exact List.all_eq_true.mp reliefangleedge31940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32040 : a<32040
      ·
        by_cases s32000 : a<32000
        ·
          exact List.all_eq_true.mp reliefangleedge31980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32020 : a<32020
          ·
            exact List.all_eq_true.mp reliefangleedge32000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32080 : a<32080
        ·
          by_cases s32060 : a<32060
          ·
            exact List.all_eq_true.mp reliefangleedge32040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32100 : a<32100
          ·
            exact List.all_eq_true.mp reliefangleedge32080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32260 : a<32260
    ·
      by_cases s32180 : a<32180
      ·
        by_cases s32140 : a<32140
        ·
          exact List.all_eq_true.mp reliefangleedge32120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32160 : a<32160
          ·
            exact List.all_eq_true.mp reliefangleedge32140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32220 : a<32220
        ·
          by_cases s32200 : a<32200
          ·
            exact List.all_eq_true.mp reliefangleedge32180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32240 : a<32240
          ·
            exact List.all_eq_true.mp reliefangleedge32220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32320 : a<32320
      ·
        by_cases s32280 : a<32280
        ·
          exact List.all_eq_true.mp reliefangleedge32260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32300 : a<32300
          ·
            exact List.all_eq_true.mp reliefangleedge32280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32360 : a<32360
        ·
          by_cases s32340 : a<32340
          ·
            exact List.all_eq_true.mp reliefangleedge32320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32380 : a<32380
          ·
            exact List.all_eq_true.mp reliefangleedge32360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge32380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
