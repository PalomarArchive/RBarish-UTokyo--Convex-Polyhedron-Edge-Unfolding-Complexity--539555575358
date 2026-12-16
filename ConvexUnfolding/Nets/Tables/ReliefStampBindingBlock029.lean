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
theorem reliefstampbinding27840 : (List.range' 27840 40).all stampTest=true := indexed_stamp_range 27840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27880 : (List.range' 27880 40).all stampTest=true := indexed_stamp_range 27880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27920 : (List.range' 27920 40).all stampTest=true := indexed_stamp_range 27920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27960 : (List.range' 27960 40).all stampTest=true := indexed_stamp_range 27960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28000 : (List.range' 28000 40).all stampTest=true := indexed_stamp_range 28000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28040 : (List.range' 28040 40).all stampTest=true := indexed_stamp_range 28040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28080 : (List.range' 28080 40).all stampTest=true := indexed_stamp_range 28080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28120 : (List.range' 28120 40).all stampTest=true := indexed_stamp_range 28120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28160 : (List.range' 28160 40).all stampTest=true := indexed_stamp_range 28160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28200 : (List.range' 28200 40).all stampTest=true := indexed_stamp_range 28200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28240 : (List.range' 28240 40).all stampTest=true := indexed_stamp_range 28240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28280 : (List.range' 28280 40).all stampTest=true := indexed_stamp_range 28280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28320 : (List.range' 28320 40).all stampTest=true := indexed_stamp_range 28320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28360 : (List.range' 28360 40).all stampTest=true := indexed_stamp_range 28360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28400 : (List.range' 28400 40).all stampTest=true := indexed_stamp_range 28400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28440 : (List.range' 28440 40).all stampTest=true := indexed_stamp_range 28440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28480 : (List.range' 28480 40).all stampTest=true := indexed_stamp_range 28480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28520 : (List.range' 28520 40).all stampTest=true := indexed_stamp_range 28520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28560 : (List.range' 28560 40).all stampTest=true := indexed_stamp_range 28560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28600 : (List.range' 28600 40).all stampTest=true := indexed_stamp_range 28600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28640 : (List.range' 28640 40).all stampTest=true := indexed_stamp_range 28640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28680 : (List.range' 28680 40).all stampTest=true := indexed_stamp_range 28680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28720 : (List.range' 28720 40).all stampTest=true := indexed_stamp_range 28720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28760 : (List.range' 28760 40).all stampTest=true := indexed_stamp_range 28760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding29 (a : Nat) (lo : 27840≤a) (hi : a<28800) : stampTest a=true := by
  by_cases s28320 : a<28320
  ·
    by_cases s28080 : a<28080
    ·
      by_cases s27960 : a<27960
      ·
        by_cases s27880 : a<27880
        ·
          exact List.all_eq_true.mp reliefstampbinding27840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27920 : a<27920
          ·
            exact List.all_eq_true.mp reliefstampbinding27880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding27920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28000 : a<28000
        ·
          exact List.all_eq_true.mp reliefstampbinding27960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28040 : a<28040
          ·
            exact List.all_eq_true.mp reliefstampbinding28000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding28040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28200 : a<28200
      ·
        by_cases s28120 : a<28120
        ·
          exact List.all_eq_true.mp reliefstampbinding28080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28160 : a<28160
          ·
            exact List.all_eq_true.mp reliefstampbinding28120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding28160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28240 : a<28240
        ·
          exact List.all_eq_true.mp reliefstampbinding28200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28280 : a<28280
          ·
            exact List.all_eq_true.mp reliefstampbinding28240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding28280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s28560 : a<28560
    ·
      by_cases s28440 : a<28440
      ·
        by_cases s28360 : a<28360
        ·
          exact List.all_eq_true.mp reliefstampbinding28320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28400 : a<28400
          ·
            exact List.all_eq_true.mp reliefstampbinding28360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding28400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28480 : a<28480
        ·
          exact List.all_eq_true.mp reliefstampbinding28440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28520 : a<28520
          ·
            exact List.all_eq_true.mp reliefstampbinding28480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding28520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28680 : a<28680
      ·
        by_cases s28600 : a<28600
        ·
          exact List.all_eq_true.mp reliefstampbinding28560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28640 : a<28640
          ·
            exact List.all_eq_true.mp reliefstampbinding28600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding28640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28720 : a<28720
        ·
          exact List.all_eq_true.mp reliefstampbinding28680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28760 : a<28760
          ·
            exact List.all_eq_true.mp reliefstampbinding28720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding28760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
