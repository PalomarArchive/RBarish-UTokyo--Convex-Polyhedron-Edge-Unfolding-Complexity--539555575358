module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge30780 : (List.range' 30780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30800 : (List.range' 30800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30820 : (List.range' 30820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30840 : (List.range' 30840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30860 : (List.range' 30860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30880 : (List.range' 30880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30900 : (List.range' 30900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30920 : (List.range' 30920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30940 : (List.range' 30940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30960 : (List.range' 30960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge30980 : (List.range' 30980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31000 : (List.range' 31000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31020 : (List.range' 31020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31040 : (List.range' 31040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31060 : (List.range' 31060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31080 : (List.range' 31080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31100 : (List.range' 31100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31120 : (List.range' 31120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31140 : (List.range' 31140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31160 : (List.range' 31160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31180 : (List.range' 31180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31200 : (List.range' 31200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31220 : (List.range' 31220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31240 : (List.range' 31240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31260 : (List.range' 31260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31280 : (List.range' 31280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge31300 : (List.range' 31300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge57 (a : Nat) (lo : 30780≤a) (hi : a<31320) : numericAngleCheck a=true := by
  by_cases s31040 : a<31040
  ·
    by_cases s30900 : a<30900
    ·
      by_cases s30840 : a<30840
      ·
        by_cases s30800 : a<30800
        ·
          exact List.all_eq_true.mp reliefangleedge30780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30820 : a<30820
          ·
            exact List.all_eq_true.mp reliefangleedge30800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30860 : a<30860
        ·
          exact List.all_eq_true.mp reliefangleedge30840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30880 : a<30880
          ·
            exact List.all_eq_true.mp reliefangleedge30860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30960 : a<30960
      ·
        by_cases s30920 : a<30920
        ·
          exact List.all_eq_true.mp reliefangleedge30900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30940 : a<30940
          ·
            exact List.all_eq_true.mp reliefangleedge30920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31000 : a<31000
        ·
          by_cases s30980 : a<30980
          ·
            exact List.all_eq_true.mp reliefangleedge30960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge30980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31020 : a<31020
          ·
            exact List.all_eq_true.mp reliefangleedge31000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31180 : a<31180
    ·
      by_cases s31100 : a<31100
      ·
        by_cases s31060 : a<31060
        ·
          exact List.all_eq_true.mp reliefangleedge31040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31080 : a<31080
          ·
            exact List.all_eq_true.mp reliefangleedge31060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31140 : a<31140
        ·
          by_cases s31120 : a<31120
          ·
            exact List.all_eq_true.mp reliefangleedge31100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31160 : a<31160
          ·
            exact List.all_eq_true.mp reliefangleedge31140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31240 : a<31240
      ·
        by_cases s31200 : a<31200
        ·
          exact List.all_eq_true.mp reliefangleedge31180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31220 : a<31220
          ·
            exact List.all_eq_true.mp reliefangleedge31200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31280 : a<31280
        ·
          by_cases s31260 : a<31260
          ·
            exact List.all_eq_true.mp reliefangleedge31240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31300 : a<31300
          ·
            exact List.all_eq_true.mp reliefangleedge31280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge31300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
