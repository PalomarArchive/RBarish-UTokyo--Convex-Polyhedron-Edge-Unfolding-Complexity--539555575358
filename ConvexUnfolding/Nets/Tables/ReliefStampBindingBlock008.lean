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
theorem reliefstampbinding7680 : (List.range' 7680 40).all stampTest=true := indexed_stamp_range 7680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7720 : (List.range' 7720 40).all stampTest=true := indexed_stamp_range 7720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7760 : (List.range' 7760 40).all stampTest=true := indexed_stamp_range 7760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7800 : (List.range' 7800 40).all stampTest=true := indexed_stamp_range 7800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7840 : (List.range' 7840 40).all stampTest=true := indexed_stamp_range 7840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7880 : (List.range' 7880 40).all stampTest=true := indexed_stamp_range 7880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7920 : (List.range' 7920 40).all stampTest=true := indexed_stamp_range 7920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7960 : (List.range' 7960 40).all stampTest=true := indexed_stamp_range 7960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8000 : (List.range' 8000 40).all stampTest=true := indexed_stamp_range 8000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8040 : (List.range' 8040 40).all stampTest=true := indexed_stamp_range 8040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8080 : (List.range' 8080 40).all stampTest=true := indexed_stamp_range 8080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8120 : (List.range' 8120 40).all stampTest=true := indexed_stamp_range 8120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8160 : (List.range' 8160 40).all stampTest=true := indexed_stamp_range 8160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8200 : (List.range' 8200 40).all stampTest=true := indexed_stamp_range 8200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8240 : (List.range' 8240 40).all stampTest=true := indexed_stamp_range 8240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8280 : (List.range' 8280 40).all stampTest=true := indexed_stamp_range 8280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8320 : (List.range' 8320 40).all stampTest=true := indexed_stamp_range 8320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8360 : (List.range' 8360 40).all stampTest=true := indexed_stamp_range 8360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8400 : (List.range' 8400 40).all stampTest=true := indexed_stamp_range 8400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8440 : (List.range' 8440 40).all stampTest=true := indexed_stamp_range 8440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8480 : (List.range' 8480 40).all stampTest=true := indexed_stamp_range 8480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8520 : (List.range' 8520 40).all stampTest=true := indexed_stamp_range 8520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8560 : (List.range' 8560 40).all stampTest=true := indexed_stamp_range 8560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8600 : (List.range' 8600 40).all stampTest=true := indexed_stamp_range 8600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding8 (a : Nat) (lo : 7680≤a) (hi : a<8640) : stampTest a=true := by
  by_cases s8160 : a<8160
  ·
    by_cases s7920 : a<7920
    ·
      by_cases s7800 : a<7800
      ·
        by_cases s7720 : a<7720
        ·
          exact List.all_eq_true.mp reliefstampbinding7680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7760 : a<7760
          ·
            exact List.all_eq_true.mp reliefstampbinding7720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding7760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7840 : a<7840
        ·
          exact List.all_eq_true.mp reliefstampbinding7800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7880 : a<7880
          ·
            exact List.all_eq_true.mp reliefstampbinding7840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding7880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8040 : a<8040
      ·
        by_cases s7960 : a<7960
        ·
          exact List.all_eq_true.mp reliefstampbinding7920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8000 : a<8000
          ·
            exact List.all_eq_true.mp reliefstampbinding7960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding8000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8080 : a<8080
        ·
          exact List.all_eq_true.mp reliefstampbinding8040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8120 : a<8120
          ·
            exact List.all_eq_true.mp reliefstampbinding8080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding8120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8400 : a<8400
    ·
      by_cases s8280 : a<8280
      ·
        by_cases s8200 : a<8200
        ·
          exact List.all_eq_true.mp reliefstampbinding8160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8240 : a<8240
          ·
            exact List.all_eq_true.mp reliefstampbinding8200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding8240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8320 : a<8320
        ·
          exact List.all_eq_true.mp reliefstampbinding8280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8360 : a<8360
          ·
            exact List.all_eq_true.mp reliefstampbinding8320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding8360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8520 : a<8520
      ·
        by_cases s8440 : a<8440
        ·
          exact List.all_eq_true.mp reliefstampbinding8400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8480 : a<8480
          ·
            exact List.all_eq_true.mp reliefstampbinding8440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding8480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8560 : a<8560
        ·
          exact List.all_eq_true.mp reliefstampbinding8520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8600 : a<8600
          ·
            exact List.all_eq_true.mp reliefstampbinding8560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding8600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
