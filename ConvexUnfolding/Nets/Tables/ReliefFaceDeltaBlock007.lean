module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieffacedelta2940 : (List.range' 2940 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2960 : (List.range' 2960 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2980 : (List.range' 2980 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3000 : (List.range' 3000 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3020 : (List.range' 3020 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3040 : (List.range' 3040 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3060 : (List.range' 3060 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3080 : (List.range' 3080 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3100 : (List.range' 3100 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3120 : (List.range' 3120 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3140 : (List.range' 3140 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3160 : (List.range' 3160 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3180 : (List.range' 3180 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3200 : (List.range' 3200 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3220 : (List.range' 3220 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3240 : (List.range' 3240 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3260 : (List.range' 3260 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3280 : (List.range' 3280 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3300 : (List.range' 3300 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3320 : (List.range' 3320 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3340 : (List.range' 3340 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
theorem checkRegionReliefFaceDelta7 (a : Nat) (lo : 2940≤a) (hi : a<3360) : deltaCheck a=true := by
  by_cases s3140 : a<3140
  ·
    by_cases s3040 : a<3040
    ·
      by_cases s2980 : a<2980
      ·
        by_cases s2960 : a<2960
        ·
          exact List.all_eq_true.mp relieffacedelta2940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta2960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3000 : a<3000
        ·
          exact List.all_eq_true.mp relieffacedelta2980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3020 : a<3020
          ·
            exact List.all_eq_true.mp relieffacedelta3000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3080 : a<3080
      ·
        by_cases s3060 : a<3060
        ·
          exact List.all_eq_true.mp relieffacedelta3040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta3060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3100 : a<3100
        ·
          exact List.all_eq_true.mp relieffacedelta3080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3120 : a<3120
          ·
            exact List.all_eq_true.mp relieffacedelta3100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3240 : a<3240
    ·
      by_cases s3180 : a<3180
      ·
        by_cases s3160 : a<3160
        ·
          exact List.all_eq_true.mp relieffacedelta3140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta3160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3200 : a<3200
        ·
          exact List.all_eq_true.mp relieffacedelta3180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3220 : a<3220
          ·
            exact List.all_eq_true.mp relieffacedelta3200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3300 : a<3300
      ·
        by_cases s3260 : a<3260
        ·
          exact List.all_eq_true.mp relieffacedelta3240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3280 : a<3280
          ·
            exact List.all_eq_true.mp relieffacedelta3260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3320 : a<3320
        ·
          exact List.all_eq_true.mp relieffacedelta3300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3340 : a<3340
          ·
            exact List.all_eq_true.mp relieffacedelta3320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
