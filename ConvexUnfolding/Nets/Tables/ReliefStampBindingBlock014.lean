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
theorem reliefstampbinding13440 : (List.range' 13440 40).all stampTest=true := indexed_stamp_range 13440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13480 : (List.range' 13480 40).all stampTest=true := indexed_stamp_range 13480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13520 : (List.range' 13520 40).all stampTest=true := indexed_stamp_range 13520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13560 : (List.range' 13560 40).all stampTest=true := indexed_stamp_range 13560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13600 : (List.range' 13600 40).all stampTest=true := indexed_stamp_range 13600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13640 : (List.range' 13640 40).all stampTest=true := indexed_stamp_range 13640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13680 : (List.range' 13680 40).all stampTest=true := indexed_stamp_range 13680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13720 : (List.range' 13720 40).all stampTest=true := indexed_stamp_range 13720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13760 : (List.range' 13760 40).all stampTest=true := indexed_stamp_range 13760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13800 : (List.range' 13800 40).all stampTest=true := indexed_stamp_range 13800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13840 : (List.range' 13840 40).all stampTest=true := indexed_stamp_range 13840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13880 : (List.range' 13880 40).all stampTest=true := indexed_stamp_range 13880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13920 : (List.range' 13920 40).all stampTest=true := indexed_stamp_range 13920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding13960 : (List.range' 13960 40).all stampTest=true := indexed_stamp_range 13960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14000 : (List.range' 14000 40).all stampTest=true := indexed_stamp_range 14000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14040 : (List.range' 14040 40).all stampTest=true := indexed_stamp_range 14040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14080 : (List.range' 14080 40).all stampTest=true := indexed_stamp_range 14080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14120 : (List.range' 14120 40).all stampTest=true := indexed_stamp_range 14120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14160 : (List.range' 14160 40).all stampTest=true := indexed_stamp_range 14160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14200 : (List.range' 14200 40).all stampTest=true := indexed_stamp_range 14200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14240 : (List.range' 14240 40).all stampTest=true := indexed_stamp_range 14240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14280 : (List.range' 14280 40).all stampTest=true := indexed_stamp_range 14280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14320 : (List.range' 14320 40).all stampTest=true := indexed_stamp_range 14320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14360 : (List.range' 14360 40).all stampTest=true := indexed_stamp_range 14360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding14 (a : Nat) (lo : 13440≤a) (hi : a<14400) : stampTest a=true := by
  by_cases s13920 : a<13920
  ·
    by_cases s13680 : a<13680
    ·
      by_cases s13560 : a<13560
      ·
        by_cases s13480 : a<13480
        ·
          exact List.all_eq_true.mp reliefstampbinding13440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13520 : a<13520
          ·
            exact List.all_eq_true.mp reliefstampbinding13480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding13520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13600 : a<13600
        ·
          exact List.all_eq_true.mp reliefstampbinding13560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13640 : a<13640
          ·
            exact List.all_eq_true.mp reliefstampbinding13600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding13640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13800 : a<13800
      ·
        by_cases s13720 : a<13720
        ·
          exact List.all_eq_true.mp reliefstampbinding13680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13760 : a<13760
          ·
            exact List.all_eq_true.mp reliefstampbinding13720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding13760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13840 : a<13840
        ·
          exact List.all_eq_true.mp reliefstampbinding13800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13880 : a<13880
          ·
            exact List.all_eq_true.mp reliefstampbinding13840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding13880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14160 : a<14160
    ·
      by_cases s14040 : a<14040
      ·
        by_cases s13960 : a<13960
        ·
          exact List.all_eq_true.mp reliefstampbinding13920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14000 : a<14000
          ·
            exact List.all_eq_true.mp reliefstampbinding13960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding14000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14080 : a<14080
        ·
          exact List.all_eq_true.mp reliefstampbinding14040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14120 : a<14120
          ·
            exact List.all_eq_true.mp reliefstampbinding14080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding14120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14280 : a<14280
      ·
        by_cases s14200 : a<14200
        ·
          exact List.all_eq_true.mp reliefstampbinding14160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14240 : a<14240
          ·
            exact List.all_eq_true.mp reliefstampbinding14200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding14240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14320 : a<14320
        ·
          exact List.all_eq_true.mp reliefstampbinding14280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14360 : a<14360
          ·
            exact List.all_eq_true.mp reliefstampbinding14320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding14360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
