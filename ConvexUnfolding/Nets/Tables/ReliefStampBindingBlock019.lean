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
theorem reliefstampbinding18240 : (List.range' 18240 40).all stampTest=true := indexed_stamp_range 18240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18280 : (List.range' 18280 40).all stampTest=true := indexed_stamp_range 18280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18320 : (List.range' 18320 40).all stampTest=true := indexed_stamp_range 18320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18360 : (List.range' 18360 40).all stampTest=true := indexed_stamp_range 18360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18400 : (List.range' 18400 40).all stampTest=true := indexed_stamp_range 18400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18440 : (List.range' 18440 40).all stampTest=true := indexed_stamp_range 18440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18480 : (List.range' 18480 40).all stampTest=true := indexed_stamp_range 18480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18520 : (List.range' 18520 40).all stampTest=true := indexed_stamp_range 18520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18560 : (List.range' 18560 40).all stampTest=true := indexed_stamp_range 18560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18600 : (List.range' 18600 40).all stampTest=true := indexed_stamp_range 18600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18640 : (List.range' 18640 40).all stampTest=true := indexed_stamp_range 18640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18680 : (List.range' 18680 40).all stampTest=true := indexed_stamp_range 18680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18720 : (List.range' 18720 40).all stampTest=true := indexed_stamp_range 18720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18760 : (List.range' 18760 40).all stampTest=true := indexed_stamp_range 18760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18800 : (List.range' 18800 40).all stampTest=true := indexed_stamp_range 18800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18840 : (List.range' 18840 40).all stampTest=true := indexed_stamp_range 18840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18880 : (List.range' 18880 40).all stampTest=true := indexed_stamp_range 18880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18920 : (List.range' 18920 40).all stampTest=true := indexed_stamp_range 18920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18960 : (List.range' 18960 40).all stampTest=true := indexed_stamp_range 18960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19000 : (List.range' 19000 40).all stampTest=true := indexed_stamp_range 19000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19040 : (List.range' 19040 40).all stampTest=true := indexed_stamp_range 19040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19080 : (List.range' 19080 40).all stampTest=true := indexed_stamp_range 19080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19120 : (List.range' 19120 40).all stampTest=true := indexed_stamp_range 19120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19160 : (List.range' 19160 40).all stampTest=true := indexed_stamp_range 19160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding19 (a : Nat) (lo : 18240≤a) (hi : a<19200) : stampTest a=true := by
  by_cases s18720 : a<18720
  ·
    by_cases s18480 : a<18480
    ·
      by_cases s18360 : a<18360
      ·
        by_cases s18280 : a<18280
        ·
          exact List.all_eq_true.mp reliefstampbinding18240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18320 : a<18320
          ·
            exact List.all_eq_true.mp reliefstampbinding18280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding18320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18400 : a<18400
        ·
          exact List.all_eq_true.mp reliefstampbinding18360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18440 : a<18440
          ·
            exact List.all_eq_true.mp reliefstampbinding18400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding18440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18600 : a<18600
      ·
        by_cases s18520 : a<18520
        ·
          exact List.all_eq_true.mp reliefstampbinding18480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18560 : a<18560
          ·
            exact List.all_eq_true.mp reliefstampbinding18520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding18560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18640 : a<18640
        ·
          exact List.all_eq_true.mp reliefstampbinding18600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18680 : a<18680
          ·
            exact List.all_eq_true.mp reliefstampbinding18640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding18680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s18960 : a<18960
    ·
      by_cases s18840 : a<18840
      ·
        by_cases s18760 : a<18760
        ·
          exact List.all_eq_true.mp reliefstampbinding18720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18800 : a<18800
          ·
            exact List.all_eq_true.mp reliefstampbinding18760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding18800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18880 : a<18880
        ·
          exact List.all_eq_true.mp reliefstampbinding18840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18920 : a<18920
          ·
            exact List.all_eq_true.mp reliefstampbinding18880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding18920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19080 : a<19080
      ·
        by_cases s19000 : a<19000
        ·
          exact List.all_eq_true.mp reliefstampbinding18960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19040 : a<19040
          ·
            exact List.all_eq_true.mp reliefstampbinding19000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding19040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19120 : a<19120
        ·
          exact List.all_eq_true.mp reliefstampbinding19080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19160 : a<19160
          ·
            exact List.all_eq_true.mp reliefstampbinding19120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding19160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
