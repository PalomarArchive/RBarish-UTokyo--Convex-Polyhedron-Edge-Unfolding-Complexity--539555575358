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
theorem reliefstampbinding16320 : (List.range' 16320 40).all stampTest=true := indexed_stamp_range 16320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16360 : (List.range' 16360 40).all stampTest=true := indexed_stamp_range 16360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16400 : (List.range' 16400 40).all stampTest=true := indexed_stamp_range 16400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16440 : (List.range' 16440 40).all stampTest=true := indexed_stamp_range 16440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16480 : (List.range' 16480 40).all stampTest=true := indexed_stamp_range 16480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16520 : (List.range' 16520 40).all stampTest=true := indexed_stamp_range 16520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16560 : (List.range' 16560 40).all stampTest=true := indexed_stamp_range 16560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16600 : (List.range' 16600 40).all stampTest=true := indexed_stamp_range 16600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16640 : (List.range' 16640 40).all stampTest=true := indexed_stamp_range 16640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16680 : (List.range' 16680 40).all stampTest=true := indexed_stamp_range 16680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16720 : (List.range' 16720 40).all stampTest=true := indexed_stamp_range 16720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16760 : (List.range' 16760 40).all stampTest=true := indexed_stamp_range 16760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16800 : (List.range' 16800 40).all stampTest=true := indexed_stamp_range 16800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16840 : (List.range' 16840 40).all stampTest=true := indexed_stamp_range 16840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16880 : (List.range' 16880 40).all stampTest=true := indexed_stamp_range 16880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16920 : (List.range' 16920 40).all stampTest=true := indexed_stamp_range 16920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding16960 : (List.range' 16960 40).all stampTest=true := indexed_stamp_range 16960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17000 : (List.range' 17000 40).all stampTest=true := indexed_stamp_range 17000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17040 : (List.range' 17040 40).all stampTest=true := indexed_stamp_range 17040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17080 : (List.range' 17080 40).all stampTest=true := indexed_stamp_range 17080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17120 : (List.range' 17120 40).all stampTest=true := indexed_stamp_range 17120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17160 : (List.range' 17160 40).all stampTest=true := indexed_stamp_range 17160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17200 : (List.range' 17200 40).all stampTest=true := indexed_stamp_range 17200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17240 : (List.range' 17240 40).all stampTest=true := indexed_stamp_range 17240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding17 (a : Nat) (lo : 16320≤a) (hi : a<17280) : stampTest a=true := by
  by_cases s16800 : a<16800
  ·
    by_cases s16560 : a<16560
    ·
      by_cases s16440 : a<16440
      ·
        by_cases s16360 : a<16360
        ·
          exact List.all_eq_true.mp reliefstampbinding16320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16400 : a<16400
          ·
            exact List.all_eq_true.mp reliefstampbinding16360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding16400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16480 : a<16480
        ·
          exact List.all_eq_true.mp reliefstampbinding16440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16520 : a<16520
          ·
            exact List.all_eq_true.mp reliefstampbinding16480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding16520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s16680 : a<16680
      ·
        by_cases s16600 : a<16600
        ·
          exact List.all_eq_true.mp reliefstampbinding16560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16640 : a<16640
          ·
            exact List.all_eq_true.mp reliefstampbinding16600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding16640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16720 : a<16720
        ·
          exact List.all_eq_true.mp reliefstampbinding16680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16760 : a<16760
          ·
            exact List.all_eq_true.mp reliefstampbinding16720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding16760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s17040 : a<17040
    ·
      by_cases s16920 : a<16920
      ·
        by_cases s16840 : a<16840
        ·
          exact List.all_eq_true.mp reliefstampbinding16800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16880 : a<16880
          ·
            exact List.all_eq_true.mp reliefstampbinding16840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding16880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16960 : a<16960
        ·
          exact List.all_eq_true.mp reliefstampbinding16920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17000 : a<17000
          ·
            exact List.all_eq_true.mp reliefstampbinding16960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding17000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s17160 : a<17160
      ·
        by_cases s17080 : a<17080
        ·
          exact List.all_eq_true.mp reliefstampbinding17040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17120 : a<17120
          ·
            exact List.all_eq_true.mp reliefstampbinding17080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding17120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17200 : a<17200
        ·
          exact List.all_eq_true.mp reliefstampbinding17160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17240 : a<17240
          ·
            exact List.all_eq_true.mp reliefstampbinding17200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding17240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
