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
theorem reliefstampbinding21120 : (List.range' 21120 40).all stampTest=true := indexed_stamp_range 21120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21160 : (List.range' 21160 40).all stampTest=true := indexed_stamp_range 21160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21200 : (List.range' 21200 40).all stampTest=true := indexed_stamp_range 21200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21240 : (List.range' 21240 40).all stampTest=true := indexed_stamp_range 21240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21280 : (List.range' 21280 40).all stampTest=true := indexed_stamp_range 21280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21320 : (List.range' 21320 40).all stampTest=true := indexed_stamp_range 21320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21360 : (List.range' 21360 40).all stampTest=true := indexed_stamp_range 21360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21400 : (List.range' 21400 40).all stampTest=true := indexed_stamp_range 21400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21440 : (List.range' 21440 40).all stampTest=true := indexed_stamp_range 21440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21480 : (List.range' 21480 40).all stampTest=true := indexed_stamp_range 21480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21520 : (List.range' 21520 40).all stampTest=true := indexed_stamp_range 21520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21560 : (List.range' 21560 40).all stampTest=true := indexed_stamp_range 21560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21600 : (List.range' 21600 40).all stampTest=true := indexed_stamp_range 21600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21640 : (List.range' 21640 40).all stampTest=true := indexed_stamp_range 21640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21680 : (List.range' 21680 40).all stampTest=true := indexed_stamp_range 21680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21720 : (List.range' 21720 40).all stampTest=true := indexed_stamp_range 21720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21760 : (List.range' 21760 40).all stampTest=true := indexed_stamp_range 21760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21800 : (List.range' 21800 40).all stampTest=true := indexed_stamp_range 21800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21840 : (List.range' 21840 40).all stampTest=true := indexed_stamp_range 21840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21880 : (List.range' 21880 40).all stampTest=true := indexed_stamp_range 21880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21920 : (List.range' 21920 40).all stampTest=true := indexed_stamp_range 21920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding21960 : (List.range' 21960 40).all stampTest=true := indexed_stamp_range 21960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22000 : (List.range' 22000 40).all stampTest=true := indexed_stamp_range 22000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22040 : (List.range' 22040 40).all stampTest=true := indexed_stamp_range 22040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding22 (a : Nat) (lo : 21120≤a) (hi : a<22080) : stampTest a=true := by
  by_cases s21600 : a<21600
  ·
    by_cases s21360 : a<21360
    ·
      by_cases s21240 : a<21240
      ·
        by_cases s21160 : a<21160
        ·
          exact List.all_eq_true.mp reliefstampbinding21120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21200 : a<21200
          ·
            exact List.all_eq_true.mp reliefstampbinding21160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding21200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21280 : a<21280
        ·
          exact List.all_eq_true.mp reliefstampbinding21240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21320 : a<21320
          ·
            exact List.all_eq_true.mp reliefstampbinding21280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding21320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s21480 : a<21480
      ·
        by_cases s21400 : a<21400
        ·
          exact List.all_eq_true.mp reliefstampbinding21360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21440 : a<21440
          ·
            exact List.all_eq_true.mp reliefstampbinding21400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding21440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21520 : a<21520
        ·
          exact List.all_eq_true.mp reliefstampbinding21480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21560 : a<21560
          ·
            exact List.all_eq_true.mp reliefstampbinding21520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding21560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s21840 : a<21840
    ·
      by_cases s21720 : a<21720
      ·
        by_cases s21640 : a<21640
        ·
          exact List.all_eq_true.mp reliefstampbinding21600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21680 : a<21680
          ·
            exact List.all_eq_true.mp reliefstampbinding21640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding21680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21760 : a<21760
        ·
          exact List.all_eq_true.mp reliefstampbinding21720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21800 : a<21800
          ·
            exact List.all_eq_true.mp reliefstampbinding21760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding21800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s21960 : a<21960
      ·
        by_cases s21880 : a<21880
        ·
          exact List.all_eq_true.mp reliefstampbinding21840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s21920 : a<21920
          ·
            exact List.all_eq_true.mp reliefstampbinding21880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding21920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22000 : a<22000
        ·
          exact List.all_eq_true.mp reliefstampbinding21960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22040 : a<22040
          ·
            exact List.all_eq_true.mp reliefstampbinding22000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding22040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
