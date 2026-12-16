module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge4860 : (List.range' 4860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4880 : (List.range' 4880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4900 : (List.range' 4900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4920 : (List.range' 4920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4940 : (List.range' 4940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4960 : (List.range' 4960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4980 : (List.range' 4980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5000 : (List.range' 5000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5020 : (List.range' 5020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5040 : (List.range' 5040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5060 : (List.range' 5060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5080 : (List.range' 5080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5100 : (List.range' 5100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5120 : (List.range' 5120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5140 : (List.range' 5140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5160 : (List.range' 5160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5180 : (List.range' 5180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5200 : (List.range' 5200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5220 : (List.range' 5220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5240 : (List.range' 5240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5260 : (List.range' 5260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5280 : (List.range' 5280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5300 : (List.range' 5300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5320 : (List.range' 5320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5340 : (List.range' 5340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5360 : (List.range' 5360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5380 : (List.range' 5380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge9 (a : Nat) (lo : 4860≤a) (hi : a<5400) : numericAngleCheck a=true := by
  by_cases s5120 : a<5120
  ·
    by_cases s4980 : a<4980
    ·
      by_cases s4920 : a<4920
      ·
        by_cases s4880 : a<4880
        ·
          exact List.all_eq_true.mp reliefangleedge4860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4900 : a<4900
          ·
            exact List.all_eq_true.mp reliefangleedge4880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4940 : a<4940
        ·
          exact List.all_eq_true.mp reliefangleedge4920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4960 : a<4960
          ·
            exact List.all_eq_true.mp reliefangleedge4940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5040 : a<5040
      ·
        by_cases s5000 : a<5000
        ·
          exact List.all_eq_true.mp reliefangleedge4980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5020 : a<5020
          ·
            exact List.all_eq_true.mp reliefangleedge5000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5080 : a<5080
        ·
          by_cases s5060 : a<5060
          ·
            exact List.all_eq_true.mp reliefangleedge5040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5100 : a<5100
          ·
            exact List.all_eq_true.mp reliefangleedge5080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5260 : a<5260
    ·
      by_cases s5180 : a<5180
      ·
        by_cases s5140 : a<5140
        ·
          exact List.all_eq_true.mp reliefangleedge5120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5160 : a<5160
          ·
            exact List.all_eq_true.mp reliefangleedge5140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5220 : a<5220
        ·
          by_cases s5200 : a<5200
          ·
            exact List.all_eq_true.mp reliefangleedge5180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5240 : a<5240
          ·
            exact List.all_eq_true.mp reliefangleedge5220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5320 : a<5320
      ·
        by_cases s5280 : a<5280
        ·
          exact List.all_eq_true.mp reliefangleedge5260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5300 : a<5300
          ·
            exact List.all_eq_true.mp reliefangleedge5280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5360 : a<5360
        ·
          by_cases s5340 : a<5340
          ·
            exact List.all_eq_true.mp reliefangleedge5320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5380 : a<5380
          ·
            exact List.all_eq_true.mp reliefangleedge5360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
