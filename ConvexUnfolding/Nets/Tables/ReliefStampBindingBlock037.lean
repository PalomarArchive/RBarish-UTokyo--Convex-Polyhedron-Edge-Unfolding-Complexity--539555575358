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
theorem reliefstampbinding35520 : (List.range' 35520 40).all stampTest=true := indexed_stamp_range 35520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35560 : (List.range' 35560 40).all stampTest=true := indexed_stamp_range 35560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35600 : (List.range' 35600 40).all stampTest=true := indexed_stamp_range 35600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35640 : (List.range' 35640 40).all stampTest=true := indexed_stamp_range 35640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35680 : (List.range' 35680 40).all stampTest=true := indexed_stamp_range 35680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35720 : (List.range' 35720 40).all stampTest=true := indexed_stamp_range 35720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35760 : (List.range' 35760 40).all stampTest=true := indexed_stamp_range 35760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35800 : (List.range' 35800 40).all stampTest=true := indexed_stamp_range 35800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35840 : (List.range' 35840 40).all stampTest=true := indexed_stamp_range 35840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35880 : (List.range' 35880 40).all stampTest=true := indexed_stamp_range 35880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35920 : (List.range' 35920 40).all stampTest=true := indexed_stamp_range 35920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35960 : (List.range' 35960 40).all stampTest=true := indexed_stamp_range 35960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36000 : (List.range' 36000 40).all stampTest=true := indexed_stamp_range 36000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36040 : (List.range' 36040 40).all stampTest=true := indexed_stamp_range 36040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36080 : (List.range' 36080 40).all stampTest=true := indexed_stamp_range 36080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36120 : (List.range' 36120 40).all stampTest=true := indexed_stamp_range 36120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36160 : (List.range' 36160 40).all stampTest=true := indexed_stamp_range 36160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36200 : (List.range' 36200 40).all stampTest=true := indexed_stamp_range 36200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36240 : (List.range' 36240 40).all stampTest=true := indexed_stamp_range 36240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36280 : (List.range' 36280 40).all stampTest=true := indexed_stamp_range 36280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36320 : (List.range' 36320 40).all stampTest=true := indexed_stamp_range 36320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36360 : (List.range' 36360 40).all stampTest=true := indexed_stamp_range 36360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36400 : (List.range' 36400 40).all stampTest=true := indexed_stamp_range 36400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding36440 : (List.range' 36440 40).all stampTest=true := indexed_stamp_range 36440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding37 (a : Nat) (lo : 35520≤a) (hi : a<36480) : stampTest a=true := by
  by_cases s36000 : a<36000
  ·
    by_cases s35760 : a<35760
    ·
      by_cases s35640 : a<35640
      ·
        by_cases s35560 : a<35560
        ·
          exact List.all_eq_true.mp reliefstampbinding35520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35600 : a<35600
          ·
            exact List.all_eq_true.mp reliefstampbinding35560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding35600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35680 : a<35680
        ·
          exact List.all_eq_true.mp reliefstampbinding35640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35720 : a<35720
          ·
            exact List.all_eq_true.mp reliefstampbinding35680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding35720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s35880 : a<35880
      ·
        by_cases s35800 : a<35800
        ·
          exact List.all_eq_true.mp reliefstampbinding35760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35840 : a<35840
          ·
            exact List.all_eq_true.mp reliefstampbinding35800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding35840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35920 : a<35920
        ·
          exact List.all_eq_true.mp reliefstampbinding35880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35960 : a<35960
          ·
            exact List.all_eq_true.mp reliefstampbinding35920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding35960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s36240 : a<36240
    ·
      by_cases s36120 : a<36120
      ·
        by_cases s36040 : a<36040
        ·
          exact List.all_eq_true.mp reliefstampbinding36000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36080 : a<36080
          ·
            exact List.all_eq_true.mp reliefstampbinding36040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding36080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36160 : a<36160
        ·
          exact List.all_eq_true.mp reliefstampbinding36120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36200 : a<36200
          ·
            exact List.all_eq_true.mp reliefstampbinding36160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding36200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s36360 : a<36360
      ·
        by_cases s36280 : a<36280
        ·
          exact List.all_eq_true.mp reliefstampbinding36240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36320 : a<36320
          ·
            exact List.all_eq_true.mp reliefstampbinding36280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding36320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36400 : a<36400
        ·
          exact List.all_eq_true.mp reliefstampbinding36360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36440 : a<36440
          ·
            exact List.all_eq_true.mp reliefstampbinding36400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding36440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
