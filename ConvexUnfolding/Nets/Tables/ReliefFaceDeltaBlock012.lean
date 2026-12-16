module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieffacedelta5040 : (List.range' 5040 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5060 : (List.range' 5060 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5080 : (List.range' 5080 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5100 : (List.range' 5100 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5120 : (List.range' 5120 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5140 : (List.range' 5140 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5160 : (List.range' 5160 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5180 : (List.range' 5180 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5200 : (List.range' 5200 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5220 : (List.range' 5220 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5240 : (List.range' 5240 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5260 : (List.range' 5260 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5280 : (List.range' 5280 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5300 : (List.range' 5300 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5320 : (List.range' 5320 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5340 : (List.range' 5340 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5360 : (List.range' 5360 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta5380 : (List.range' 5380 11).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
theorem checkRegionReliefFaceDelta12 (a : Nat) (lo : 5040≤a) (hi : a<5391) : deltaCheck a=true := by
  by_cases s5220 : a<5220
  ·
    by_cases s5120 : a<5120
    ·
      by_cases s5080 : a<5080
      ·
        by_cases s5060 : a<5060
        ·
          exact List.all_eq_true.mp relieffacedelta5040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta5060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5100 : a<5100
        ·
          exact List.all_eq_true.mp relieffacedelta5080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta5100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5160 : a<5160
      ·
        by_cases s5140 : a<5140
        ·
          exact List.all_eq_true.mp relieffacedelta5120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta5140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5180 : a<5180
        ·
          exact List.all_eq_true.mp relieffacedelta5160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5200 : a<5200
          ·
            exact List.all_eq_true.mp relieffacedelta5180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta5200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5300 : a<5300
    ·
      by_cases s5260 : a<5260
      ·
        by_cases s5240 : a<5240
        ·
          exact List.all_eq_true.mp relieffacedelta5220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta5240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5280 : a<5280
        ·
          exact List.all_eq_true.mp relieffacedelta5260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta5280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5340 : a<5340
      ·
        by_cases s5320 : a<5320
        ·
          exact List.all_eq_true.mp relieffacedelta5300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta5320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5360 : a<5360
        ·
          exact List.all_eq_true.mp relieffacedelta5340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5380 : a<5380
          ·
            exact List.all_eq_true.mp relieffacedelta5360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta5380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
