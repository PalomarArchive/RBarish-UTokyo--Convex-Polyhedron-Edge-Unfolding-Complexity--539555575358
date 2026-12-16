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
theorem reliefstampbinding26880 : (List.range' 26880 40).all stampTest=true := indexed_stamp_range 26880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26920 : (List.range' 26920 40).all stampTest=true := indexed_stamp_range 26920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26960 : (List.range' 26960 40).all stampTest=true := indexed_stamp_range 26960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27000 : (List.range' 27000 40).all stampTest=true := indexed_stamp_range 27000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27040 : (List.range' 27040 40).all stampTest=true := indexed_stamp_range 27040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27080 : (List.range' 27080 40).all stampTest=true := indexed_stamp_range 27080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27120 : (List.range' 27120 40).all stampTest=true := indexed_stamp_range 27120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27160 : (List.range' 27160 40).all stampTest=true := indexed_stamp_range 27160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27200 : (List.range' 27200 40).all stampTest=true := indexed_stamp_range 27200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27240 : (List.range' 27240 40).all stampTest=true := indexed_stamp_range 27240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27280 : (List.range' 27280 40).all stampTest=true := indexed_stamp_range 27280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27320 : (List.range' 27320 40).all stampTest=true := indexed_stamp_range 27320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27360 : (List.range' 27360 40).all stampTest=true := indexed_stamp_range 27360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27400 : (List.range' 27400 40).all stampTest=true := indexed_stamp_range 27400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27440 : (List.range' 27440 40).all stampTest=true := indexed_stamp_range 27440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27480 : (List.range' 27480 40).all stampTest=true := indexed_stamp_range 27480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27520 : (List.range' 27520 40).all stampTest=true := indexed_stamp_range 27520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27560 : (List.range' 27560 40).all stampTest=true := indexed_stamp_range 27560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27600 : (List.range' 27600 40).all stampTest=true := indexed_stamp_range 27600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27640 : (List.range' 27640 40).all stampTest=true := indexed_stamp_range 27640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27680 : (List.range' 27680 40).all stampTest=true := indexed_stamp_range 27680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27720 : (List.range' 27720 40).all stampTest=true := indexed_stamp_range 27720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27760 : (List.range' 27760 40).all stampTest=true := indexed_stamp_range 27760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding27800 : (List.range' 27800 40).all stampTest=true := indexed_stamp_range 27800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding28 (a : Nat) (lo : 26880≤a) (hi : a<27840) : stampTest a=true := by
  by_cases s27360 : a<27360
  ·
    by_cases s27120 : a<27120
    ·
      by_cases s27000 : a<27000
      ·
        by_cases s26920 : a<26920
        ·
          exact List.all_eq_true.mp reliefstampbinding26880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26960 : a<26960
          ·
            exact List.all_eq_true.mp reliefstampbinding26920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding26960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27040 : a<27040
        ·
          exact List.all_eq_true.mp reliefstampbinding27000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27080 : a<27080
          ·
            exact List.all_eq_true.mp reliefstampbinding27040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding27080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s27240 : a<27240
      ·
        by_cases s27160 : a<27160
        ·
          exact List.all_eq_true.mp reliefstampbinding27120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27200 : a<27200
          ·
            exact List.all_eq_true.mp reliefstampbinding27160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding27200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27280 : a<27280
        ·
          exact List.all_eq_true.mp reliefstampbinding27240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27320 : a<27320
          ·
            exact List.all_eq_true.mp reliefstampbinding27280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding27320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s27600 : a<27600
    ·
      by_cases s27480 : a<27480
      ·
        by_cases s27400 : a<27400
        ·
          exact List.all_eq_true.mp reliefstampbinding27360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27440 : a<27440
          ·
            exact List.all_eq_true.mp reliefstampbinding27400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding27440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27520 : a<27520
        ·
          exact List.all_eq_true.mp reliefstampbinding27480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27560 : a<27560
          ·
            exact List.all_eq_true.mp reliefstampbinding27520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding27560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s27720 : a<27720
      ·
        by_cases s27640 : a<27640
        ·
          exact List.all_eq_true.mp reliefstampbinding27600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27680 : a<27680
          ·
            exact List.all_eq_true.mp reliefstampbinding27640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding27680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27760 : a<27760
        ·
          exact List.all_eq_true.mp reliefstampbinding27720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27800 : a<27800
          ·
            exact List.all_eq_true.mp reliefstampbinding27760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding27800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
