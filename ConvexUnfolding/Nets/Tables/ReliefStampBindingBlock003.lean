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
theorem reliefstampbinding2880 : (List.range' 2880 40).all stampTest=true := indexed_stamp_range 2880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2920 : (List.range' 2920 40).all stampTest=true := indexed_stamp_range 2920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding2960 : (List.range' 2960 40).all stampTest=true := indexed_stamp_range 2960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3000 : (List.range' 3000 40).all stampTest=true := indexed_stamp_range 3000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3040 : (List.range' 3040 40).all stampTest=true := indexed_stamp_range 3040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3080 : (List.range' 3080 40).all stampTest=true := indexed_stamp_range 3080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3120 : (List.range' 3120 40).all stampTest=true := indexed_stamp_range 3120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3160 : (List.range' 3160 40).all stampTest=true := indexed_stamp_range 3160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3200 : (List.range' 3200 40).all stampTest=true := indexed_stamp_range 3200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3240 : (List.range' 3240 40).all stampTest=true := indexed_stamp_range 3240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3280 : (List.range' 3280 40).all stampTest=true := indexed_stamp_range 3280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3320 : (List.range' 3320 40).all stampTest=true := indexed_stamp_range 3320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3360 : (List.range' 3360 40).all stampTest=true := indexed_stamp_range 3360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3400 : (List.range' 3400 40).all stampTest=true := indexed_stamp_range 3400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3440 : (List.range' 3440 40).all stampTest=true := indexed_stamp_range 3440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3480 : (List.range' 3480 40).all stampTest=true := indexed_stamp_range 3480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3520 : (List.range' 3520 40).all stampTest=true := indexed_stamp_range 3520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3560 : (List.range' 3560 40).all stampTest=true := indexed_stamp_range 3560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3600 : (List.range' 3600 40).all stampTest=true := indexed_stamp_range 3600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3640 : (List.range' 3640 40).all stampTest=true := indexed_stamp_range 3640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3680 : (List.range' 3680 40).all stampTest=true := indexed_stamp_range 3680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3720 : (List.range' 3720 40).all stampTest=true := indexed_stamp_range 3720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3760 : (List.range' 3760 40).all stampTest=true := indexed_stamp_range 3760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3800 : (List.range' 3800 40).all stampTest=true := indexed_stamp_range 3800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding3 (a : Nat) (lo : 2880≤a) (hi : a<3840) : stampTest a=true := by
  by_cases s3360 : a<3360
  ·
    by_cases s3120 : a<3120
    ·
      by_cases s3000 : a<3000
      ·
        by_cases s2920 : a<2920
        ·
          exact List.all_eq_true.mp reliefstampbinding2880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2960 : a<2960
          ·
            exact List.all_eq_true.mp reliefstampbinding2920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding2960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3040 : a<3040
        ·
          exact List.all_eq_true.mp reliefstampbinding3000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3080 : a<3080
          ·
            exact List.all_eq_true.mp reliefstampbinding3040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding3080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3240 : a<3240
      ·
        by_cases s3160 : a<3160
        ·
          exact List.all_eq_true.mp reliefstampbinding3120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3200 : a<3200
          ·
            exact List.all_eq_true.mp reliefstampbinding3160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding3200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3280 : a<3280
        ·
          exact List.all_eq_true.mp reliefstampbinding3240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3320 : a<3320
          ·
            exact List.all_eq_true.mp reliefstampbinding3280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding3320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3600 : a<3600
    ·
      by_cases s3480 : a<3480
      ·
        by_cases s3400 : a<3400
        ·
          exact List.all_eq_true.mp reliefstampbinding3360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3440 : a<3440
          ·
            exact List.all_eq_true.mp reliefstampbinding3400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding3440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3520 : a<3520
        ·
          exact List.all_eq_true.mp reliefstampbinding3480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3560 : a<3560
          ·
            exact List.all_eq_true.mp reliefstampbinding3520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding3560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3720 : a<3720
      ·
        by_cases s3640 : a<3640
        ·
          exact List.all_eq_true.mp reliefstampbinding3600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3680 : a<3680
          ·
            exact List.all_eq_true.mp reliefstampbinding3640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding3680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3760 : a<3760
        ·
          exact List.all_eq_true.mp reliefstampbinding3720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3800 : a<3800
          ·
            exact List.all_eq_true.mp reliefstampbinding3760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding3800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
