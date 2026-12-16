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
theorem reliefstampbinding15360 : (List.range' 15360 40).all stampTest=true := indexed_stamp_range 15360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15400 : (List.range' 15400 40).all stampTest=true := indexed_stamp_range 15400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15440 : (List.range' 15440 40).all stampTest=true := indexed_stamp_range 15440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15480 : (List.range' 15480 40).all stampTest=true := indexed_stamp_range 15480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15520 : (List.range' 15520 40).all stampTest=true := indexed_stamp_range 15520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15560 : (List.range' 15560 40).all stampTest=true := indexed_stamp_range 15560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15600 : (List.range' 15600 40).all stampTest=true := indexed_stamp_range 15600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15640 : (List.range' 15640 40).all stampTest=true := indexed_stamp_range 15640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15680 : (List.range' 15680 40).all stampTest=true := indexed_stamp_range 15680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15720 : (List.range' 15720 40).all stampTest=true := indexed_stamp_range 15720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15760 : (List.range' 15760 40).all stampTest=true := indexed_stamp_range 15760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15800 : (List.range' 15800 40).all stampTest=true := indexed_stamp_range 15800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15840 : (List.range' 15840 40).all stampTest=true := indexed_stamp_range 15840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15880 : (List.range' 15880 40).all stampTest=true := indexed_stamp_range 15880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15920 : (List.range' 15920 40).all stampTest=true := indexed_stamp_range 15920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15960 : (List.range' 15960 40).all stampTest=true := indexed_stamp_range 15960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16000 : (List.range' 16000 40).all stampTest=true := indexed_stamp_range 16000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16040 : (List.range' 16040 40).all stampTest=true := indexed_stamp_range 16040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16080 : (List.range' 16080 40).all stampTest=true := indexed_stamp_range 16080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16120 : (List.range' 16120 40).all stampTest=true := indexed_stamp_range 16120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16160 : (List.range' 16160 40).all stampTest=true := indexed_stamp_range 16160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16200 : (List.range' 16200 40).all stampTest=true := indexed_stamp_range 16200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16240 : (List.range' 16240 40).all stampTest=true := indexed_stamp_range 16240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16280 : (List.range' 16280 40).all stampTest=true := indexed_stamp_range 16280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding16 (a : Nat) (lo : 15360≤a) (hi : a<16320) : stampTest a=true := by
  by_cases s15840 : a<15840
  ·
    by_cases s15600 : a<15600
    ·
      by_cases s15480 : a<15480
      ·
        by_cases s15400 : a<15400
        ·
          exact List.all_eq_true.mp reliefstampbinding15360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15440 : a<15440
          ·
            exact List.all_eq_true.mp reliefstampbinding15400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding15440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15520 : a<15520
        ·
          exact List.all_eq_true.mp reliefstampbinding15480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15560 : a<15560
          ·
            exact List.all_eq_true.mp reliefstampbinding15520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding15560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15720 : a<15720
      ·
        by_cases s15640 : a<15640
        ·
          exact List.all_eq_true.mp reliefstampbinding15600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15680 : a<15680
          ·
            exact List.all_eq_true.mp reliefstampbinding15640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding15680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15760 : a<15760
        ·
          exact List.all_eq_true.mp reliefstampbinding15720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15800 : a<15800
          ·
            exact List.all_eq_true.mp reliefstampbinding15760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding15800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s16080 : a<16080
    ·
      by_cases s15960 : a<15960
      ·
        by_cases s15880 : a<15880
        ·
          exact List.all_eq_true.mp reliefstampbinding15840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15920 : a<15920
          ·
            exact List.all_eq_true.mp reliefstampbinding15880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding15920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16000 : a<16000
        ·
          exact List.all_eq_true.mp reliefstampbinding15960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16040 : a<16040
          ·
            exact List.all_eq_true.mp reliefstampbinding16000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding16040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s16200 : a<16200
      ·
        by_cases s16120 : a<16120
        ·
          exact List.all_eq_true.mp reliefstampbinding16080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16160 : a<16160
          ·
            exact List.all_eq_true.mp reliefstampbinding16120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding16160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16240 : a<16240
        ·
          exact List.all_eq_true.mp reliefstampbinding16200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16280 : a<16280
          ·
            exact List.all_eq_true.mp reliefstampbinding16240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding16280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
