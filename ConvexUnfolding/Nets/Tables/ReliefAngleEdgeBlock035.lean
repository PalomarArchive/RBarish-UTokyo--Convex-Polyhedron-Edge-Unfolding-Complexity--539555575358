module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge18900 : (List.range' 18900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18920 : (List.range' 18920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18940 : (List.range' 18940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18960 : (List.range' 18960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18980 : (List.range' 18980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19000 : (List.range' 19000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19020 : (List.range' 19020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19040 : (List.range' 19040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19060 : (List.range' 19060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19080 : (List.range' 19080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19100 : (List.range' 19100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19120 : (List.range' 19120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19140 : (List.range' 19140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19160 : (List.range' 19160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19180 : (List.range' 19180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19200 : (List.range' 19200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19220 : (List.range' 19220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19240 : (List.range' 19240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19260 : (List.range' 19260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19280 : (List.range' 19280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19300 : (List.range' 19300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19320 : (List.range' 19320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19340 : (List.range' 19340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19360 : (List.range' 19360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19380 : (List.range' 19380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19400 : (List.range' 19400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge19420 : (List.range' 19420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge35 (a : Nat) (lo : 18900≤a) (hi : a<19440) : numericAngleCheck a=true := by
  by_cases s19160 : a<19160
  ·
    by_cases s19020 : a<19020
    ·
      by_cases s18960 : a<18960
      ·
        by_cases s18920 : a<18920
        ·
          exact List.all_eq_true.mp reliefangleedge18900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18940 : a<18940
          ·
            exact List.all_eq_true.mp reliefangleedge18920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18980 : a<18980
        ·
          exact List.all_eq_true.mp reliefangleedge18960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19000 : a<19000
          ·
            exact List.all_eq_true.mp reliefangleedge18980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19080 : a<19080
      ·
        by_cases s19040 : a<19040
        ·
          exact List.all_eq_true.mp reliefangleedge19020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19060 : a<19060
          ·
            exact List.all_eq_true.mp reliefangleedge19040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19120 : a<19120
        ·
          by_cases s19100 : a<19100
          ·
            exact List.all_eq_true.mp reliefangleedge19080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19140 : a<19140
          ·
            exact List.all_eq_true.mp reliefangleedge19120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s19300 : a<19300
    ·
      by_cases s19220 : a<19220
      ·
        by_cases s19180 : a<19180
        ·
          exact List.all_eq_true.mp reliefangleedge19160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19200 : a<19200
          ·
            exact List.all_eq_true.mp reliefangleedge19180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19260 : a<19260
        ·
          by_cases s19240 : a<19240
          ·
            exact List.all_eq_true.mp reliefangleedge19220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19280 : a<19280
          ·
            exact List.all_eq_true.mp reliefangleedge19260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19360 : a<19360
      ·
        by_cases s19320 : a<19320
        ·
          exact List.all_eq_true.mp reliefangleedge19300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19340 : a<19340
          ·
            exact List.all_eq_true.mp reliefangleedge19320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19400 : a<19400
        ·
          by_cases s19380 : a<19380
          ·
            exact List.all_eq_true.mp reliefangleedge19360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19420 : a<19420
          ·
            exact List.all_eq_true.mp reliefangleedge19400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge19420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
