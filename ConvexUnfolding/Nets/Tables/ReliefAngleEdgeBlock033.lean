module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge17820 : (List.range' 17820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17840 : (List.range' 17840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17860 : (List.range' 17860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17880 : (List.range' 17880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17900 : (List.range' 17900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17920 : (List.range' 17920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17940 : (List.range' 17940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17960 : (List.range' 17960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge17980 : (List.range' 17980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18000 : (List.range' 18000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18020 : (List.range' 18020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18040 : (List.range' 18040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18060 : (List.range' 18060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18080 : (List.range' 18080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18100 : (List.range' 18100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18120 : (List.range' 18120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18140 : (List.range' 18140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18160 : (List.range' 18160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18180 : (List.range' 18180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18200 : (List.range' 18200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18220 : (List.range' 18220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18240 : (List.range' 18240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18260 : (List.range' 18260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18280 : (List.range' 18280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18300 : (List.range' 18300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18320 : (List.range' 18320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge18340 : (List.range' 18340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge33 (a : Nat) (lo : 17820≤a) (hi : a<18360) : numericAngleCheck a=true := by
  by_cases s18080 : a<18080
  ·
    by_cases s17940 : a<17940
    ·
      by_cases s17880 : a<17880
      ·
        by_cases s17840 : a<17840
        ·
          exact List.all_eq_true.mp reliefangleedge17820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17860 : a<17860
          ·
            exact List.all_eq_true.mp reliefangleedge17840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17900 : a<17900
        ·
          exact List.all_eq_true.mp reliefangleedge17880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17920 : a<17920
          ·
            exact List.all_eq_true.mp reliefangleedge17900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18000 : a<18000
      ·
        by_cases s17960 : a<17960
        ·
          exact List.all_eq_true.mp reliefangleedge17940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17980 : a<17980
          ·
            exact List.all_eq_true.mp reliefangleedge17960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge17980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18040 : a<18040
        ·
          by_cases s18020 : a<18020
          ·
            exact List.all_eq_true.mp reliefangleedge18000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18060 : a<18060
          ·
            exact List.all_eq_true.mp reliefangleedge18040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s18220 : a<18220
    ·
      by_cases s18140 : a<18140
      ·
        by_cases s18100 : a<18100
        ·
          exact List.all_eq_true.mp reliefangleedge18080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18120 : a<18120
          ·
            exact List.all_eq_true.mp reliefangleedge18100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18180 : a<18180
        ·
          by_cases s18160 : a<18160
          ·
            exact List.all_eq_true.mp reliefangleedge18140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18200 : a<18200
          ·
            exact List.all_eq_true.mp reliefangleedge18180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18280 : a<18280
      ·
        by_cases s18240 : a<18240
        ·
          exact List.all_eq_true.mp reliefangleedge18220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18260 : a<18260
          ·
            exact List.all_eq_true.mp reliefangleedge18240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18320 : a<18320
        ·
          by_cases s18300 : a<18300
          ·
            exact List.all_eq_true.mp reliefangleedge18280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18340 : a<18340
          ·
            exact List.all_eq_true.mp reliefangleedge18320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge18340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
