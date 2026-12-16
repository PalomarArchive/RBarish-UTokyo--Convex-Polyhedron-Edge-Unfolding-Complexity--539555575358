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
theorem reliefstampbinding6720 : (List.range' 6720 40).all stampTest=true := indexed_stamp_range 6720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6760 : (List.range' 6760 40).all stampTest=true := indexed_stamp_range 6760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6800 : (List.range' 6800 40).all stampTest=true := indexed_stamp_range 6800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6840 : (List.range' 6840 40).all stampTest=true := indexed_stamp_range 6840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6880 : (List.range' 6880 40).all stampTest=true := indexed_stamp_range 6880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6920 : (List.range' 6920 40).all stampTest=true := indexed_stamp_range 6920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6960 : (List.range' 6960 40).all stampTest=true := indexed_stamp_range 6960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7000 : (List.range' 7000 40).all stampTest=true := indexed_stamp_range 7000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7040 : (List.range' 7040 40).all stampTest=true := indexed_stamp_range 7040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7080 : (List.range' 7080 40).all stampTest=true := indexed_stamp_range 7080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7120 : (List.range' 7120 40).all stampTest=true := indexed_stamp_range 7120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7160 : (List.range' 7160 40).all stampTest=true := indexed_stamp_range 7160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7200 : (List.range' 7200 40).all stampTest=true := indexed_stamp_range 7200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7240 : (List.range' 7240 40).all stampTest=true := indexed_stamp_range 7240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7280 : (List.range' 7280 40).all stampTest=true := indexed_stamp_range 7280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7320 : (List.range' 7320 40).all stampTest=true := indexed_stamp_range 7320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7360 : (List.range' 7360 40).all stampTest=true := indexed_stamp_range 7360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7400 : (List.range' 7400 40).all stampTest=true := indexed_stamp_range 7400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7440 : (List.range' 7440 40).all stampTest=true := indexed_stamp_range 7440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7480 : (List.range' 7480 40).all stampTest=true := indexed_stamp_range 7480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7520 : (List.range' 7520 40).all stampTest=true := indexed_stamp_range 7520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7560 : (List.range' 7560 40).all stampTest=true := indexed_stamp_range 7560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7600 : (List.range' 7600 40).all stampTest=true := indexed_stamp_range 7600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding7640 : (List.range' 7640 40).all stampTest=true := indexed_stamp_range 7640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding7 (a : Nat) (lo : 6720≤a) (hi : a<7680) : stampTest a=true := by
  by_cases s7200 : a<7200
  ·
    by_cases s6960 : a<6960
    ·
      by_cases s6840 : a<6840
      ·
        by_cases s6760 : a<6760
        ·
          exact List.all_eq_true.mp reliefstampbinding6720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6800 : a<6800
          ·
            exact List.all_eq_true.mp reliefstampbinding6760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding6800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6880 : a<6880
        ·
          exact List.all_eq_true.mp reliefstampbinding6840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6920 : a<6920
          ·
            exact List.all_eq_true.mp reliefstampbinding6880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding6920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7080 : a<7080
      ·
        by_cases s7000 : a<7000
        ·
          exact List.all_eq_true.mp reliefstampbinding6960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7040 : a<7040
          ·
            exact List.all_eq_true.mp reliefstampbinding7000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding7040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7120 : a<7120
        ·
          exact List.all_eq_true.mp reliefstampbinding7080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7160 : a<7160
          ·
            exact List.all_eq_true.mp reliefstampbinding7120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding7160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7440 : a<7440
    ·
      by_cases s7320 : a<7320
      ·
        by_cases s7240 : a<7240
        ·
          exact List.all_eq_true.mp reliefstampbinding7200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7280 : a<7280
          ·
            exact List.all_eq_true.mp reliefstampbinding7240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding7280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7360 : a<7360
        ·
          exact List.all_eq_true.mp reliefstampbinding7320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7400 : a<7400
          ·
            exact List.all_eq_true.mp reliefstampbinding7360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding7400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7560 : a<7560
      ·
        by_cases s7480 : a<7480
        ·
          exact List.all_eq_true.mp reliefstampbinding7440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7520 : a<7520
          ·
            exact List.all_eq_true.mp reliefstampbinding7480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding7520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7600 : a<7600
        ·
          exact List.all_eq_true.mp reliefstampbinding7560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7640 : a<7640
          ·
            exact List.all_eq_true.mp reliefstampbinding7600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding7640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
