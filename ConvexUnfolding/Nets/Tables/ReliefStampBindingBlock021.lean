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
theorem reliefstampbinding20160 : (List.range' 20160 40).all stampTest=true := indexed_stamp_range 20160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20200 : (List.range' 20200 40).all stampTest=true := indexed_stamp_range 20200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20240 : (List.range' 20240 40).all stampTest=true := indexed_stamp_range 20240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20280 : (List.range' 20280 40).all stampTest=true := indexed_stamp_range 20280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20320 : (List.range' 20320 40).all stampTest=true := indexed_stamp_range 20320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20360 : (List.range' 20360 40).all stampTest=true := indexed_stamp_range 20360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20400 : (List.range' 20400 40).all stampTest=true := indexed_stamp_range 20400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20440 : (List.range' 20440 40).all stampTest=true := indexed_stamp_range 20440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20480 : (List.range' 20480 40).all stampTest=true := indexed_stamp_range 20480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20520 : (List.range' 20520 40).all stampTest=true := indexed_stamp_range 20520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20560 : (List.range' 20560 40).all stampTest=true := indexed_stamp_range 20560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20600 : (List.range' 20600 40).all stampTest=true := indexed_stamp_range 20600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20640 : (List.range' 20640 40).all stampTest=true := indexed_stamp_range 20640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20680 : (List.range' 20680 40).all stampTest=true := indexed_stamp_range 20680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20720 : (List.range' 20720 40).all stampTest=true := indexed_stamp_range 20720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20760 : (List.range' 20760 40).all stampTest=true := indexed_stamp_range 20760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20800 : (List.range' 20800 40).all stampTest=true := indexed_stamp_range 20800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20840 : (List.range' 20840 40).all stampTest=true := indexed_stamp_range 20840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20880 : (List.range' 20880 40).all stampTest=true := indexed_stamp_range 20880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20920 : (List.range' 20920 40).all stampTest=true := indexed_stamp_range 20920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20960 : (List.range' 20960 40).all stampTest=true := indexed_stamp_range 20960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21000 : (List.range' 21000 40).all stampTest=true := indexed_stamp_range 21000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21040 : (List.range' 21040 40).all stampTest=true := indexed_stamp_range 21040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21080 : (List.range' 21080 40).all stampTest=true := indexed_stamp_range 21080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding21 (a : Nat) (lo : 20160≤a) (hi : a<21120) : stampTest a=true := by
  by_cases s20640 : a<20640
  ·
    by_cases s20400 : a<20400
    ·
      by_cases s20280 : a<20280
      ·
        by_cases s20200 : a<20200
        ·
          exact List.all_eq_true.mp reliefstampbinding20160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20240 : a<20240
          ·
            exact List.all_eq_true.mp reliefstampbinding20200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding20240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20320 : a<20320
        ·
          exact List.all_eq_true.mp reliefstampbinding20280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20360 : a<20360
          ·
            exact List.all_eq_true.mp reliefstampbinding20320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding20360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20520 : a<20520
      ·
        by_cases s20440 : a<20440
        ·
          exact List.all_eq_true.mp reliefstampbinding20400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20480 : a<20480
          ·
            exact List.all_eq_true.mp reliefstampbinding20440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding20480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20560 : a<20560
        ·
          exact List.all_eq_true.mp reliefstampbinding20520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20600 : a<20600
          ·
            exact List.all_eq_true.mp reliefstampbinding20560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding20600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s20880 : a<20880
    ·
      by_cases s20760 : a<20760
      ·
        by_cases s20680 : a<20680
        ·
          exact List.all_eq_true.mp reliefstampbinding20640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20720 : a<20720
          ·
            exact List.all_eq_true.mp reliefstampbinding20680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding20720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20800 : a<20800
        ·
          exact List.all_eq_true.mp reliefstampbinding20760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20840 : a<20840
          ·
            exact List.all_eq_true.mp reliefstampbinding20800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding20840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s21000 : a<21000
      ·
        by_cases s20920 : a<20920
        ·
          exact List.all_eq_true.mp reliefstampbinding20880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20960 : a<20960
          ·
            exact List.all_eq_true.mp reliefstampbinding20920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding20960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21040 : a<21040
        ·
          exact List.all_eq_true.mp reliefstampbinding21000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21080 : a<21080
          ·
            exact List.all_eq_true.mp reliefstampbinding21040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding21080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
