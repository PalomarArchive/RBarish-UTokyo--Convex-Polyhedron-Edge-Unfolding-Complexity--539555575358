module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge24840 : (List.range' 24840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24860 : (List.range' 24860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24880 : (List.range' 24880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24900 : (List.range' 24900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24920 : (List.range' 24920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24940 : (List.range' 24940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24960 : (List.range' 24960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24980 : (List.range' 24980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25000 : (List.range' 25000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25020 : (List.range' 25020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25040 : (List.range' 25040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25060 : (List.range' 25060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25080 : (List.range' 25080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25100 : (List.range' 25100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25120 : (List.range' 25120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25140 : (List.range' 25140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25160 : (List.range' 25160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25180 : (List.range' 25180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25200 : (List.range' 25200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25220 : (List.range' 25220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25240 : (List.range' 25240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25260 : (List.range' 25260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25280 : (List.range' 25280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25300 : (List.range' 25300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25320 : (List.range' 25320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25340 : (List.range' 25340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge25360 : (List.range' 25360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge46 (a : Nat) (lo : 24840≤a) (hi : a<25380) : numericAngleCheck a=true := by
  by_cases s25100 : a<25100
  ·
    by_cases s24960 : a<24960
    ·
      by_cases s24900 : a<24900
      ·
        by_cases s24860 : a<24860
        ·
          exact List.all_eq_true.mp reliefangleedge24840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24880 : a<24880
          ·
            exact List.all_eq_true.mp reliefangleedge24860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24920 : a<24920
        ·
          exact List.all_eq_true.mp reliefangleedge24900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24940 : a<24940
          ·
            exact List.all_eq_true.mp reliefangleedge24920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25020 : a<25020
      ·
        by_cases s24980 : a<24980
        ·
          exact List.all_eq_true.mp reliefangleedge24960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25000 : a<25000
          ·
            exact List.all_eq_true.mp reliefangleedge24980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25060 : a<25060
        ·
          by_cases s25040 : a<25040
          ·
            exact List.all_eq_true.mp reliefangleedge25020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25080 : a<25080
          ·
            exact List.all_eq_true.mp reliefangleedge25060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25240 : a<25240
    ·
      by_cases s25160 : a<25160
      ·
        by_cases s25120 : a<25120
        ·
          exact List.all_eq_true.mp reliefangleedge25100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25140 : a<25140
          ·
            exact List.all_eq_true.mp reliefangleedge25120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25200 : a<25200
        ·
          by_cases s25180 : a<25180
          ·
            exact List.all_eq_true.mp reliefangleedge25160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25220 : a<25220
          ·
            exact List.all_eq_true.mp reliefangleedge25200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25300 : a<25300
      ·
        by_cases s25260 : a<25260
        ·
          exact List.all_eq_true.mp reliefangleedge25240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25280 : a<25280
          ·
            exact List.all_eq_true.mp reliefangleedge25260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25340 : a<25340
        ·
          by_cases s25320 : a<25320
          ·
            exact List.all_eq_true.mp reliefangleedge25300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25360 : a<25360
          ·
            exact List.all_eq_true.mp reliefangleedge25340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge25360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
