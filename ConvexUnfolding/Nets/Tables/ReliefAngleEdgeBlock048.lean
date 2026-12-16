module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge25920 : (List.range' 25920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25940 : (List.range' 25940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25960 : (List.range' 25960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25980 : (List.range' 25980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26000 : (List.range' 26000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26020 : (List.range' 26020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26040 : (List.range' 26040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26060 : (List.range' 26060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26080 : (List.range' 26080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26100 : (List.range' 26100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26120 : (List.range' 26120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26140 : (List.range' 26140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26160 : (List.range' 26160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26180 : (List.range' 26180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26200 : (List.range' 26200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26220 : (List.range' 26220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26240 : (List.range' 26240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26260 : (List.range' 26260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26280 : (List.range' 26280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26300 : (List.range' 26300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26320 : (List.range' 26320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26340 : (List.range' 26340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26360 : (List.range' 26360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26380 : (List.range' 26380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26400 : (List.range' 26400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26420 : (List.range' 26420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge26440 : (List.range' 26440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge48 (a : Nat) (lo : 25920≤a) (hi : a<26460) : numericAngleCheck a=true := by
  by_cases s26180 : a<26180
  ·
    by_cases s26040 : a<26040
    ·
      by_cases s25980 : a<25980
      ·
        by_cases s25940 : a<25940
        ·
          exact List.all_eq_true.mp reliefangleedge25920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25960 : a<25960
          ·
            exact List.all_eq_true.mp reliefangleedge25940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26000 : a<26000
        ·
          exact List.all_eq_true.mp reliefangleedge25980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26020 : a<26020
          ·
            exact List.all_eq_true.mp reliefangleedge26000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26100 : a<26100
      ·
        by_cases s26060 : a<26060
        ·
          exact List.all_eq_true.mp reliefangleedge26040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26080 : a<26080
          ·
            exact List.all_eq_true.mp reliefangleedge26060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26140 : a<26140
        ·
          by_cases s26120 : a<26120
          ·
            exact List.all_eq_true.mp reliefangleedge26100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26160 : a<26160
          ·
            exact List.all_eq_true.mp reliefangleedge26140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26320 : a<26320
    ·
      by_cases s26240 : a<26240
      ·
        by_cases s26200 : a<26200
        ·
          exact List.all_eq_true.mp reliefangleedge26180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26220 : a<26220
          ·
            exact List.all_eq_true.mp reliefangleedge26200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26280 : a<26280
        ·
          by_cases s26260 : a<26260
          ·
            exact List.all_eq_true.mp reliefangleedge26240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26300 : a<26300
          ·
            exact List.all_eq_true.mp reliefangleedge26280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26380 : a<26380
      ·
        by_cases s26340 : a<26340
        ·
          exact List.all_eq_true.mp reliefangleedge26320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26360 : a<26360
          ·
            exact List.all_eq_true.mp reliefangleedge26340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26420 : a<26420
        ·
          by_cases s26400 : a<26400
          ·
            exact List.all_eq_true.mp reliefangleedge26380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26440 : a<26440
          ·
            exact List.all_eq_true.mp reliefangleedge26420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge26440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
