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
theorem reliefstampbinding12480 : (List.range' 12480 40).all stampTest=true := indexed_stamp_range 12480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12520 : (List.range' 12520 40).all stampTest=true := indexed_stamp_range 12520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12560 : (List.range' 12560 40).all stampTest=true := indexed_stamp_range 12560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12600 : (List.range' 12600 40).all stampTest=true := indexed_stamp_range 12600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12640 : (List.range' 12640 40).all stampTest=true := indexed_stamp_range 12640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12680 : (List.range' 12680 40).all stampTest=true := indexed_stamp_range 12680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12720 : (List.range' 12720 40).all stampTest=true := indexed_stamp_range 12720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12760 : (List.range' 12760 40).all stampTest=true := indexed_stamp_range 12760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12800 : (List.range' 12800 40).all stampTest=true := indexed_stamp_range 12800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12840 : (List.range' 12840 40).all stampTest=true := indexed_stamp_range 12840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12880 : (List.range' 12880 40).all stampTest=true := indexed_stamp_range 12880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12920 : (List.range' 12920 40).all stampTest=true := indexed_stamp_range 12920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12960 : (List.range' 12960 40).all stampTest=true := indexed_stamp_range 12960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13000 : (List.range' 13000 40).all stampTest=true := indexed_stamp_range 13000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13040 : (List.range' 13040 40).all stampTest=true := indexed_stamp_range 13040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13080 : (List.range' 13080 40).all stampTest=true := indexed_stamp_range 13080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13120 : (List.range' 13120 40).all stampTest=true := indexed_stamp_range 13120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13160 : (List.range' 13160 40).all stampTest=true := indexed_stamp_range 13160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13200 : (List.range' 13200 40).all stampTest=true := indexed_stamp_range 13200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13240 : (List.range' 13240 40).all stampTest=true := indexed_stamp_range 13240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13280 : (List.range' 13280 40).all stampTest=true := indexed_stamp_range 13280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13320 : (List.range' 13320 40).all stampTest=true := indexed_stamp_range 13320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13360 : (List.range' 13360 40).all stampTest=true := indexed_stamp_range 13360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13400 : (List.range' 13400 40).all stampTest=true := indexed_stamp_range 13400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding13 (a : Nat) (lo : 12480≤a) (hi : a<13440) : stampTest a=true := by
  by_cases s12960 : a<12960
  ·
    by_cases s12720 : a<12720
    ·
      by_cases s12600 : a<12600
      ·
        by_cases s12520 : a<12520
        ·
          exact List.all_eq_true.mp reliefstampbinding12480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12560 : a<12560
          ·
            exact List.all_eq_true.mp reliefstampbinding12520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding12560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12640 : a<12640
        ·
          exact List.all_eq_true.mp reliefstampbinding12600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12680 : a<12680
          ·
            exact List.all_eq_true.mp reliefstampbinding12640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding12680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s12840 : a<12840
      ·
        by_cases s12760 : a<12760
        ·
          exact List.all_eq_true.mp reliefstampbinding12720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12800 : a<12800
          ·
            exact List.all_eq_true.mp reliefstampbinding12760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding12800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12880 : a<12880
        ·
          exact List.all_eq_true.mp reliefstampbinding12840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12920 : a<12920
          ·
            exact List.all_eq_true.mp reliefstampbinding12880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding12920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13200 : a<13200
    ·
      by_cases s13080 : a<13080
      ·
        by_cases s13000 : a<13000
        ·
          exact List.all_eq_true.mp reliefstampbinding12960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13040 : a<13040
          ·
            exact List.all_eq_true.mp reliefstampbinding13000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding13040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13120 : a<13120
        ·
          exact List.all_eq_true.mp reliefstampbinding13080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13160 : a<13160
          ·
            exact List.all_eq_true.mp reliefstampbinding13120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding13160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13320 : a<13320
      ·
        by_cases s13240 : a<13240
        ·
          exact List.all_eq_true.mp reliefstampbinding13200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13280 : a<13280
          ·
            exact List.all_eq_true.mp reliefstampbinding13240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding13280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13360 : a<13360
        ·
          exact List.all_eq_true.mp reliefstampbinding13320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13400 : a<13400
          ·
            exact List.all_eq_true.mp reliefstampbinding13360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding13400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
