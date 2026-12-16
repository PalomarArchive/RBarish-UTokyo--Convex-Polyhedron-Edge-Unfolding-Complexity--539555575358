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
theorem reliefstampbinding25920 : (List.range' 25920 40).all stampTest=true := indexed_stamp_range 25920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25960 : (List.range' 25960 40).all stampTest=true := indexed_stamp_range 25960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26000 : (List.range' 26000 40).all stampTest=true := indexed_stamp_range 26000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26040 : (List.range' 26040 40).all stampTest=true := indexed_stamp_range 26040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26080 : (List.range' 26080 40).all stampTest=true := indexed_stamp_range 26080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26120 : (List.range' 26120 40).all stampTest=true := indexed_stamp_range 26120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26160 : (List.range' 26160 40).all stampTest=true := indexed_stamp_range 26160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26200 : (List.range' 26200 40).all stampTest=true := indexed_stamp_range 26200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26240 : (List.range' 26240 40).all stampTest=true := indexed_stamp_range 26240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26280 : (List.range' 26280 40).all stampTest=true := indexed_stamp_range 26280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26320 : (List.range' 26320 40).all stampTest=true := indexed_stamp_range 26320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26360 : (List.range' 26360 40).all stampTest=true := indexed_stamp_range 26360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26400 : (List.range' 26400 40).all stampTest=true := indexed_stamp_range 26400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26440 : (List.range' 26440 40).all stampTest=true := indexed_stamp_range 26440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26480 : (List.range' 26480 40).all stampTest=true := indexed_stamp_range 26480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26520 : (List.range' 26520 40).all stampTest=true := indexed_stamp_range 26520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26560 : (List.range' 26560 40).all stampTest=true := indexed_stamp_range 26560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26600 : (List.range' 26600 40).all stampTest=true := indexed_stamp_range 26600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26640 : (List.range' 26640 40).all stampTest=true := indexed_stamp_range 26640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26680 : (List.range' 26680 40).all stampTest=true := indexed_stamp_range 26680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26720 : (List.range' 26720 40).all stampTest=true := indexed_stamp_range 26720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26760 : (List.range' 26760 40).all stampTest=true := indexed_stamp_range 26760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26800 : (List.range' 26800 40).all stampTest=true := indexed_stamp_range 26800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding26840 : (List.range' 26840 40).all stampTest=true := indexed_stamp_range 26840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding27 (a : Nat) (lo : 25920≤a) (hi : a<26880) : stampTest a=true := by
  by_cases s26400 : a<26400
  ·
    by_cases s26160 : a<26160
    ·
      by_cases s26040 : a<26040
      ·
        by_cases s25960 : a<25960
        ·
          exact List.all_eq_true.mp reliefstampbinding25920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26000 : a<26000
          ·
            exact List.all_eq_true.mp reliefstampbinding25960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding26000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26080 : a<26080
        ·
          exact List.all_eq_true.mp reliefstampbinding26040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26120 : a<26120
          ·
            exact List.all_eq_true.mp reliefstampbinding26080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding26120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26280 : a<26280
      ·
        by_cases s26200 : a<26200
        ·
          exact List.all_eq_true.mp reliefstampbinding26160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26240 : a<26240
          ·
            exact List.all_eq_true.mp reliefstampbinding26200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding26240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26320 : a<26320
        ·
          exact List.all_eq_true.mp reliefstampbinding26280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26360 : a<26360
          ·
            exact List.all_eq_true.mp reliefstampbinding26320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding26360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26640 : a<26640
    ·
      by_cases s26520 : a<26520
      ·
        by_cases s26440 : a<26440
        ·
          exact List.all_eq_true.mp reliefstampbinding26400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26480 : a<26480
          ·
            exact List.all_eq_true.mp reliefstampbinding26440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding26480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26560 : a<26560
        ·
          exact List.all_eq_true.mp reliefstampbinding26520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26600 : a<26600
          ·
            exact List.all_eq_true.mp reliefstampbinding26560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding26600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26760 : a<26760
      ·
        by_cases s26680 : a<26680
        ·
          exact List.all_eq_true.mp reliefstampbinding26640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26720 : a<26720
          ·
            exact List.all_eq_true.mp reliefstampbinding26680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding26720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26800 : a<26800
        ·
          exact List.all_eq_true.mp reliefstampbinding26760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s26840 : a<26840
          ·
            exact List.all_eq_true.mp reliefstampbinding26800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding26840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
