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
theorem reliefstampbinding11520 : (List.range' 11520 40).all stampTest=true := indexed_stamp_range 11520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11560 : (List.range' 11560 40).all stampTest=true := indexed_stamp_range 11560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11600 : (List.range' 11600 40).all stampTest=true := indexed_stamp_range 11600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11640 : (List.range' 11640 40).all stampTest=true := indexed_stamp_range 11640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11680 : (List.range' 11680 40).all stampTest=true := indexed_stamp_range 11680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11720 : (List.range' 11720 40).all stampTest=true := indexed_stamp_range 11720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11760 : (List.range' 11760 40).all stampTest=true := indexed_stamp_range 11760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11800 : (List.range' 11800 40).all stampTest=true := indexed_stamp_range 11800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11840 : (List.range' 11840 40).all stampTest=true := indexed_stamp_range 11840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11880 : (List.range' 11880 40).all stampTest=true := indexed_stamp_range 11880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11920 : (List.range' 11920 40).all stampTest=true := indexed_stamp_range 11920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11960 : (List.range' 11960 40).all stampTest=true := indexed_stamp_range 11960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12000 : (List.range' 12000 40).all stampTest=true := indexed_stamp_range 12000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12040 : (List.range' 12040 40).all stampTest=true := indexed_stamp_range 12040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12080 : (List.range' 12080 40).all stampTest=true := indexed_stamp_range 12080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12120 : (List.range' 12120 40).all stampTest=true := indexed_stamp_range 12120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12160 : (List.range' 12160 40).all stampTest=true := indexed_stamp_range 12160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12200 : (List.range' 12200 40).all stampTest=true := indexed_stamp_range 12200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12240 : (List.range' 12240 40).all stampTest=true := indexed_stamp_range 12240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12280 : (List.range' 12280 40).all stampTest=true := indexed_stamp_range 12280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12320 : (List.range' 12320 40).all stampTest=true := indexed_stamp_range 12320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12360 : (List.range' 12360 40).all stampTest=true := indexed_stamp_range 12360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12400 : (List.range' 12400 40).all stampTest=true := indexed_stamp_range 12400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding12440 : (List.range' 12440 40).all stampTest=true := indexed_stamp_range 12440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding12 (a : Nat) (lo : 11520≤a) (hi : a<12480) : stampTest a=true := by
  by_cases s12000 : a<12000
  ·
    by_cases s11760 : a<11760
    ·
      by_cases s11640 : a<11640
      ·
        by_cases s11560 : a<11560
        ·
          exact List.all_eq_true.mp reliefstampbinding11520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11600 : a<11600
          ·
            exact List.all_eq_true.mp reliefstampbinding11560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding11600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11680 : a<11680
        ·
          exact List.all_eq_true.mp reliefstampbinding11640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11720 : a<11720
          ·
            exact List.all_eq_true.mp reliefstampbinding11680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding11720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s11880 : a<11880
      ·
        by_cases s11800 : a<11800
        ·
          exact List.all_eq_true.mp reliefstampbinding11760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11840 : a<11840
          ·
            exact List.all_eq_true.mp reliefstampbinding11800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding11840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11920 : a<11920
        ·
          exact List.all_eq_true.mp reliefstampbinding11880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11960 : a<11960
          ·
            exact List.all_eq_true.mp reliefstampbinding11920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding11960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s12240 : a<12240
    ·
      by_cases s12120 : a<12120
      ·
        by_cases s12040 : a<12040
        ·
          exact List.all_eq_true.mp reliefstampbinding12000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12080 : a<12080
          ·
            exact List.all_eq_true.mp reliefstampbinding12040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding12080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12160 : a<12160
        ·
          exact List.all_eq_true.mp reliefstampbinding12120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12200 : a<12200
          ·
            exact List.all_eq_true.mp reliefstampbinding12160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding12200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s12360 : a<12360
      ·
        by_cases s12280 : a<12280
        ·
          exact List.all_eq_true.mp reliefstampbinding12240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12320 : a<12320
          ·
            exact List.all_eq_true.mp reliefstampbinding12280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding12320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12400 : a<12400
        ·
          exact List.all_eq_true.mp reliefstampbinding12360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12440 : a<12440
          ·
            exact List.all_eq_true.mp reliefstampbinding12400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding12440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
