module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieffacedelta3780 : (List.range' 3780 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3800 : (List.range' 3800 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3820 : (List.range' 3820 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3840 : (List.range' 3840 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3860 : (List.range' 3860 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3880 : (List.range' 3880 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3900 : (List.range' 3900 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3920 : (List.range' 3920 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3940 : (List.range' 3940 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3960 : (List.range' 3960 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta3980 : (List.range' 3980 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta4000 : (List.range' 4000 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta4020 : (List.range' 4020 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta4040 : (List.range' 4040 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta4060 : (List.range' 4060 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta4080 : (List.range' 4080 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta4100 : (List.range' 4100 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta4120 : (List.range' 4120 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta4140 : (List.range' 4140 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta4160 : (List.range' 4160 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta4180 : (List.range' 4180 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
theorem checkRegionReliefFaceDelta9 (a : Nat) (lo : 3780≤a) (hi : a<4200) : deltaCheck a=true := by
  by_cases s3980 : a<3980
  ·
    by_cases s3880 : a<3880
    ·
      by_cases s3820 : a<3820
      ·
        by_cases s3800 : a<3800
        ·
          exact List.all_eq_true.mp relieffacedelta3780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta3800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3840 : a<3840
        ·
          exact List.all_eq_true.mp relieffacedelta3820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3860 : a<3860
          ·
            exact List.all_eq_true.mp relieffacedelta3840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3920 : a<3920
      ·
        by_cases s3900 : a<3900
        ·
          exact List.all_eq_true.mp relieffacedelta3880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta3900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3940 : a<3940
        ·
          exact List.all_eq_true.mp relieffacedelta3920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3960 : a<3960
          ·
            exact List.all_eq_true.mp relieffacedelta3940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta3960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4080 : a<4080
    ·
      by_cases s4020 : a<4020
      ·
        by_cases s4000 : a<4000
        ·
          exact List.all_eq_true.mp relieffacedelta3980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta4000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4040 : a<4040
        ·
          exact List.all_eq_true.mp relieffacedelta4020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4060 : a<4060
          ·
            exact List.all_eq_true.mp relieffacedelta4040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta4060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4140 : a<4140
      ·
        by_cases s4100 : a<4100
        ·
          exact List.all_eq_true.mp relieffacedelta4080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4120 : a<4120
          ·
            exact List.all_eq_true.mp relieffacedelta4100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta4120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4160 : a<4160
        ·
          exact List.all_eq_true.mp relieffacedelta4140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4180 : a<4180
          ·
            exact List.all_eq_true.mp relieffacedelta4160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta4180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
