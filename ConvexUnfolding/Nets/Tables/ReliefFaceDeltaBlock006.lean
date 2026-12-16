module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieffacedelta2520 : (List.range' 2520 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2540 : (List.range' 2540 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2560 : (List.range' 2560 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2580 : (List.range' 2580 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2600 : (List.range' 2600 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2620 : (List.range' 2620 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2640 : (List.range' 2640 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2660 : (List.range' 2660 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2680 : (List.range' 2680 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2700 : (List.range' 2700 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2720 : (List.range' 2720 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2740 : (List.range' 2740 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2760 : (List.range' 2760 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2780 : (List.range' 2780 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2800 : (List.range' 2800 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2820 : (List.range' 2820 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2840 : (List.range' 2840 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2860 : (List.range' 2860 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2880 : (List.range' 2880 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2900 : (List.range' 2900 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta2920 : (List.range' 2920 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
theorem checkRegionReliefFaceDelta6 (a : Nat) (lo : 2520≤a) (hi : a<2940) : deltaCheck a=true := by
  by_cases s2720 : a<2720
  ·
    by_cases s2620 : a<2620
    ·
      by_cases s2560 : a<2560
      ·
        by_cases s2540 : a<2540
        ·
          exact List.all_eq_true.mp relieffacedelta2520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta2540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2580 : a<2580
        ·
          exact List.all_eq_true.mp relieffacedelta2560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2600 : a<2600
          ·
            exact List.all_eq_true.mp relieffacedelta2580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta2600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2660 : a<2660
      ·
        by_cases s2640 : a<2640
        ·
          exact List.all_eq_true.mp relieffacedelta2620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta2640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2680 : a<2680
        ·
          exact List.all_eq_true.mp relieffacedelta2660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2700 : a<2700
          ·
            exact List.all_eq_true.mp relieffacedelta2680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta2700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2820 : a<2820
    ·
      by_cases s2760 : a<2760
      ·
        by_cases s2740 : a<2740
        ·
          exact List.all_eq_true.mp relieffacedelta2720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta2740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2780 : a<2780
        ·
          exact List.all_eq_true.mp relieffacedelta2760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2800 : a<2800
          ·
            exact List.all_eq_true.mp relieffacedelta2780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta2800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2880 : a<2880
      ·
        by_cases s2840 : a<2840
        ·
          exact List.all_eq_true.mp relieffacedelta2820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2860 : a<2860
          ·
            exact List.all_eq_true.mp relieffacedelta2840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta2860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2900 : a<2900
        ·
          exact List.all_eq_true.mp relieffacedelta2880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2920 : a<2920
          ·
            exact List.all_eq_true.mp relieffacedelta2900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta2920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
