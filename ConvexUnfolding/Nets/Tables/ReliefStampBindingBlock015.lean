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
theorem reliefstampbinding14400 : (List.range' 14400 40).all stampTest=true := indexed_stamp_range 14400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14440 : (List.range' 14440 40).all stampTest=true := indexed_stamp_range 14440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14480 : (List.range' 14480 40).all stampTest=true := indexed_stamp_range 14480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14520 : (List.range' 14520 40).all stampTest=true := indexed_stamp_range 14520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14560 : (List.range' 14560 40).all stampTest=true := indexed_stamp_range 14560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14600 : (List.range' 14600 40).all stampTest=true := indexed_stamp_range 14600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14640 : (List.range' 14640 40).all stampTest=true := indexed_stamp_range 14640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14680 : (List.range' 14680 40).all stampTest=true := indexed_stamp_range 14680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14720 : (List.range' 14720 40).all stampTest=true := indexed_stamp_range 14720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14760 : (List.range' 14760 40).all stampTest=true := indexed_stamp_range 14760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14800 : (List.range' 14800 40).all stampTest=true := indexed_stamp_range 14800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14840 : (List.range' 14840 40).all stampTest=true := indexed_stamp_range 14840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14880 : (List.range' 14880 40).all stampTest=true := indexed_stamp_range 14880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14920 : (List.range' 14920 40).all stampTest=true := indexed_stamp_range 14920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding14960 : (List.range' 14960 40).all stampTest=true := indexed_stamp_range 14960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15000 : (List.range' 15000 40).all stampTest=true := indexed_stamp_range 15000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15040 : (List.range' 15040 40).all stampTest=true := indexed_stamp_range 15040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15080 : (List.range' 15080 40).all stampTest=true := indexed_stamp_range 15080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15120 : (List.range' 15120 40).all stampTest=true := indexed_stamp_range 15120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15160 : (List.range' 15160 40).all stampTest=true := indexed_stamp_range 15160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15200 : (List.range' 15200 40).all stampTest=true := indexed_stamp_range 15200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15240 : (List.range' 15240 40).all stampTest=true := indexed_stamp_range 15240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15280 : (List.range' 15280 40).all stampTest=true := indexed_stamp_range 15280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding15320 : (List.range' 15320 40).all stampTest=true := indexed_stamp_range 15320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding15 (a : Nat) (lo : 14400≤a) (hi : a<15360) : stampTest a=true := by
  by_cases s14880 : a<14880
  ·
    by_cases s14640 : a<14640
    ·
      by_cases s14520 : a<14520
      ·
        by_cases s14440 : a<14440
        ·
          exact List.all_eq_true.mp reliefstampbinding14400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14480 : a<14480
          ·
            exact List.all_eq_true.mp reliefstampbinding14440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding14480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14560 : a<14560
        ·
          exact List.all_eq_true.mp reliefstampbinding14520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14600 : a<14600
          ·
            exact List.all_eq_true.mp reliefstampbinding14560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding14600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14760 : a<14760
      ·
        by_cases s14680 : a<14680
        ·
          exact List.all_eq_true.mp reliefstampbinding14640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14720 : a<14720
          ·
            exact List.all_eq_true.mp reliefstampbinding14680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding14720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14800 : a<14800
        ·
          exact List.all_eq_true.mp reliefstampbinding14760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14840 : a<14840
          ·
            exact List.all_eq_true.mp reliefstampbinding14800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding14840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s15120 : a<15120
    ·
      by_cases s15000 : a<15000
      ·
        by_cases s14920 : a<14920
        ·
          exact List.all_eq_true.mp reliefstampbinding14880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14960 : a<14960
          ·
            exact List.all_eq_true.mp reliefstampbinding14920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding14960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15040 : a<15040
        ·
          exact List.all_eq_true.mp reliefstampbinding15000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15080 : a<15080
          ·
            exact List.all_eq_true.mp reliefstampbinding15040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding15080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15240 : a<15240
      ·
        by_cases s15160 : a<15160
        ·
          exact List.all_eq_true.mp reliefstampbinding15120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15200 : a<15200
          ·
            exact List.all_eq_true.mp reliefstampbinding15160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding15200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15280 : a<15280
        ·
          exact List.all_eq_true.mp reliefstampbinding15240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15320 : a<15320
          ·
            exact List.all_eq_true.mp reliefstampbinding15280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding15320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
