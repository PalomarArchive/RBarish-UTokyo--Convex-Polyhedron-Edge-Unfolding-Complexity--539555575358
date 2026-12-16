module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieffacedelta840 : (List.range' 840 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta860 : (List.range' 860 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta880 : (List.range' 880 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta900 : (List.range' 900 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta920 : (List.range' 920 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta940 : (List.range' 940 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta960 : (List.range' 960 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta980 : (List.range' 980 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1000 : (List.range' 1000 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1020 : (List.range' 1020 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1040 : (List.range' 1040 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1060 : (List.range' 1060 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1080 : (List.range' 1080 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1100 : (List.range' 1100 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1120 : (List.range' 1120 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1140 : (List.range' 1140 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1160 : (List.range' 1160 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1180 : (List.range' 1180 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1200 : (List.range' 1200 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1220 : (List.range' 1220 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta1240 : (List.range' 1240 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
theorem checkRegionReliefFaceDelta2 (a : Nat) (lo : 840≤a) (hi : a<1260) : deltaCheck a=true := by
  by_cases s1040 : a<1040
  ·
    by_cases s940 : a<940
    ·
      by_cases s880 : a<880
      ·
        by_cases s860 : a<860
        ·
          exact List.all_eq_true.mp relieffacedelta840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s900 : a<900
        ·
          exact List.all_eq_true.mp relieffacedelta880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s920 : a<920
          ·
            exact List.all_eq_true.mp relieffacedelta900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s980 : a<980
      ·
        by_cases s960 : a<960
        ·
          exact List.all_eq_true.mp relieffacedelta940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1000 : a<1000
        ·
          exact List.all_eq_true.mp relieffacedelta980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1020 : a<1020
          ·
            exact List.all_eq_true.mp relieffacedelta1000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta1020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1140 : a<1140
    ·
      by_cases s1080 : a<1080
      ·
        by_cases s1060 : a<1060
        ·
          exact List.all_eq_true.mp relieffacedelta1040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta1060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1100 : a<1100
        ·
          exact List.all_eq_true.mp relieffacedelta1080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1120 : a<1120
          ·
            exact List.all_eq_true.mp relieffacedelta1100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta1120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1200 : a<1200
      ·
        by_cases s1160 : a<1160
        ·
          exact List.all_eq_true.mp relieffacedelta1140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1180 : a<1180
          ·
            exact List.all_eq_true.mp relieffacedelta1160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta1180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1220 : a<1220
        ·
          exact List.all_eq_true.mp relieffacedelta1200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1240 : a<1240
          ·
            exact List.all_eq_true.mp relieffacedelta1220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta1240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
