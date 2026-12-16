module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners
public import ConvexUnfolding.Nets.Tables.ReliefContactKeyWords
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefstampbinding1920 : (List.range' 1920 40).all stampTest=true := indexed_stamp_range 1920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1960 : (List.range' 1960 40).all stampTest=true := indexed_stamp_range 1960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2000 : (List.range' 2000 40).all stampTest=true := indexed_stamp_range 2000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2040 : (List.range' 2040 40).all stampTest=true := indexed_stamp_range 2040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2080 : (List.range' 2080 40).all stampTest=true := indexed_stamp_range 2080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2120 : (List.range' 2120 40).all stampTest=true := indexed_stamp_range 2120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2160 : (List.range' 2160 40).all stampTest=true := indexed_stamp_range 2160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2200 : (List.range' 2200 40).all stampTest=true := indexed_stamp_range 2200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2240 : (List.range' 2240 40).all stampTest=true := indexed_stamp_range 2240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2280 : (List.range' 2280 40).all stampTest=true := indexed_stamp_range 2280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2320 : (List.range' 2320 40).all stampTest=true := indexed_stamp_range 2320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2360 : (List.range' 2360 40).all stampTest=true := indexed_stamp_range 2360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2400 : (List.range' 2400 40).all stampTest=true := indexed_stamp_range 2400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2440 : (List.range' 2440 40).all stampTest=true := indexed_stamp_range 2440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2480 : (List.range' 2480 40).all stampTest=true := indexed_stamp_range 2480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2520 : (List.range' 2520 40).all stampTest=true := indexed_stamp_range 2520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2560 : (List.range' 2560 40).all stampTest=true := indexed_stamp_range 2560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2600 : (List.range' 2600 40).all stampTest=true := indexed_stamp_range 2600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2640 : (List.range' 2640 40).all stampTest=true := indexed_stamp_range 2640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2680 : (List.range' 2680 40).all stampTest=true := indexed_stamp_range 2680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2720 : (List.range' 2720 40).all stampTest=true := indexed_stamp_range 2720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2760 : (List.range' 2760 40).all stampTest=true := indexed_stamp_range 2760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2800 : (List.range' 2800 40).all stampTest=true := indexed_stamp_range 2800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2840 : (List.range' 2840 40).all stampTest=true := indexed_stamp_range 2840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding2 (a : Nat) (lo : 1920≤a) (hi : a<2880) : stampTest a=true := by
  by_cases s2400 : a<2400
  ·
    by_cases s2160 : a<2160
    ·
      by_cases s2040 : a<2040
      ·
        by_cases s1960 : a<1960
        ·
          exact List.all_eq_true.mp reliefstampbinding1920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2000 : a<2000
          ·
            exact List.all_eq_true.mp reliefstampbinding1960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding2000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2080 : a<2080
        ·
          exact List.all_eq_true.mp reliefstampbinding2040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2120 : a<2120
          ·
            exact List.all_eq_true.mp reliefstampbinding2080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding2120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2280 : a<2280
      ·
        by_cases s2200 : a<2200
        ·
          exact List.all_eq_true.mp reliefstampbinding2160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2240 : a<2240
          ·
            exact List.all_eq_true.mp reliefstampbinding2200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding2240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2320 : a<2320
        ·
          exact List.all_eq_true.mp reliefstampbinding2280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2360 : a<2360
          ·
            exact List.all_eq_true.mp reliefstampbinding2320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding2360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2640 : a<2640
    ·
      by_cases s2520 : a<2520
      ·
        by_cases s2440 : a<2440
        ·
          exact List.all_eq_true.mp reliefstampbinding2400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2480 : a<2480
          ·
            exact List.all_eq_true.mp reliefstampbinding2440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding2480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2560 : a<2560
        ·
          exact List.all_eq_true.mp reliefstampbinding2520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2600 : a<2600
          ·
            exact List.all_eq_true.mp reliefstampbinding2560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding2600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2760 : a<2760
      ·
        by_cases s2680 : a<2680
        ·
          exact List.all_eq_true.mp reliefstampbinding2640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2720 : a<2720
          ·
            exact List.all_eq_true.mp reliefstampbinding2680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding2720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2800 : a<2800
        ·
          exact List.all_eq_true.mp reliefstampbinding2760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2840 : a<2840
          ·
            exact List.all_eq_true.mp reliefstampbinding2800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding2840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
