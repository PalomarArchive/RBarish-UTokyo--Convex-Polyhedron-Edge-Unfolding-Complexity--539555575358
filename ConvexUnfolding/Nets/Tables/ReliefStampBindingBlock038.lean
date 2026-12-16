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
theorem reliefstampbinding36480 : (List.range' 36480 40).all stampTest=true := indexed_stamp_range 36480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36520 : (List.range' 36520 40).all stampTest=true := indexed_stamp_range 36520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36560 : (List.range' 36560 40).all stampTest=true := indexed_stamp_range 36560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36600 : (List.range' 36600 40).all stampTest=true := indexed_stamp_range 36600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36640 : (List.range' 36640 40).all stampTest=true := indexed_stamp_range 36640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36680 : (List.range' 36680 40).all stampTest=true := indexed_stamp_range 36680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36720 : (List.range' 36720 40).all stampTest=true := indexed_stamp_range 36720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36760 : (List.range' 36760 40).all stampTest=true := indexed_stamp_range 36760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36800 : (List.range' 36800 40).all stampTest=true := indexed_stamp_range 36800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36840 : (List.range' 36840 40).all stampTest=true := indexed_stamp_range 36840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36880 : (List.range' 36880 40).all stampTest=true := indexed_stamp_range 36880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36920 : (List.range' 36920 40).all stampTest=true := indexed_stamp_range 36920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36960 : (List.range' 36960 40).all stampTest=true := indexed_stamp_range 36960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37000 : (List.range' 37000 40).all stampTest=true := indexed_stamp_range 37000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37040 : (List.range' 37040 40).all stampTest=true := indexed_stamp_range 37040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37080 : (List.range' 37080 40).all stampTest=true := indexed_stamp_range 37080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37120 : (List.range' 37120 40).all stampTest=true := indexed_stamp_range 37120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37160 : (List.range' 37160 40).all stampTest=true := indexed_stamp_range 37160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37200 : (List.range' 37200 40).all stampTest=true := indexed_stamp_range 37200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37240 : (List.range' 37240 40).all stampTest=true := indexed_stamp_range 37240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37280 : (List.range' 37280 40).all stampTest=true := indexed_stamp_range 37280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37320 : (List.range' 37320 40).all stampTest=true := indexed_stamp_range 37320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37360 : (List.range' 37360 40).all stampTest=true := indexed_stamp_range 37360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37400 : (List.range' 37400 40).all stampTest=true := indexed_stamp_range 37400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding38 (a : Nat) (lo : 36480≤a) (hi : a<37440) : stampTest a=true := by
  by_cases s36960 : a<36960
  ·
    by_cases s36720 : a<36720
    ·
      by_cases s36600 : a<36600
      ·
        by_cases s36520 : a<36520
        ·
          exact List.all_eq_true.mp reliefstampbinding36480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36560 : a<36560
          ·
            exact List.all_eq_true.mp reliefstampbinding36520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding36560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36640 : a<36640
        ·
          exact List.all_eq_true.mp reliefstampbinding36600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36680 : a<36680
          ·
            exact List.all_eq_true.mp reliefstampbinding36640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding36680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s36840 : a<36840
      ·
        by_cases s36760 : a<36760
        ·
          exact List.all_eq_true.mp reliefstampbinding36720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36800 : a<36800
          ·
            exact List.all_eq_true.mp reliefstampbinding36760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding36800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36880 : a<36880
        ·
          exact List.all_eq_true.mp reliefstampbinding36840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36920 : a<36920
          ·
            exact List.all_eq_true.mp reliefstampbinding36880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding36920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s37200 : a<37200
    ·
      by_cases s37080 : a<37080
      ·
        by_cases s37000 : a<37000
        ·
          exact List.all_eq_true.mp reliefstampbinding36960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37040 : a<37040
          ·
            exact List.all_eq_true.mp reliefstampbinding37000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding37040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37120 : a<37120
        ·
          exact List.all_eq_true.mp reliefstampbinding37080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37160 : a<37160
          ·
            exact List.all_eq_true.mp reliefstampbinding37120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding37160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s37320 : a<37320
      ·
        by_cases s37240 : a<37240
        ·
          exact List.all_eq_true.mp reliefstampbinding37200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37280 : a<37280
          ·
            exact List.all_eq_true.mp reliefstampbinding37240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding37280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37360 : a<37360
        ·
          exact List.all_eq_true.mp reliefstampbinding37320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37400 : a<37400
          ·
            exact List.all_eq_true.mp reliefstampbinding37360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding37400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
