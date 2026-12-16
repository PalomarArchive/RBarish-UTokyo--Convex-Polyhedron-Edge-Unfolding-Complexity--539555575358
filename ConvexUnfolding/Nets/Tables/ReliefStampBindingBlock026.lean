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
theorem reliefstampbinding24960 : (List.range' 24960 40).all stampTest=true := indexed_stamp_range 24960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25000 : (List.range' 25000 40).all stampTest=true := indexed_stamp_range 25000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25040 : (List.range' 25040 40).all stampTest=true := indexed_stamp_range 25040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25080 : (List.range' 25080 40).all stampTest=true := indexed_stamp_range 25080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25120 : (List.range' 25120 40).all stampTest=true := indexed_stamp_range 25120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25160 : (List.range' 25160 40).all stampTest=true := indexed_stamp_range 25160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25200 : (List.range' 25200 40).all stampTest=true := indexed_stamp_range 25200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25240 : (List.range' 25240 40).all stampTest=true := indexed_stamp_range 25240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25280 : (List.range' 25280 40).all stampTest=true := indexed_stamp_range 25280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25320 : (List.range' 25320 40).all stampTest=true := indexed_stamp_range 25320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25360 : (List.range' 25360 40).all stampTest=true := indexed_stamp_range 25360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25400 : (List.range' 25400 40).all stampTest=true := indexed_stamp_range 25400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25440 : (List.range' 25440 40).all stampTest=true := indexed_stamp_range 25440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25480 : (List.range' 25480 40).all stampTest=true := indexed_stamp_range 25480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25520 : (List.range' 25520 40).all stampTest=true := indexed_stamp_range 25520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25560 : (List.range' 25560 40).all stampTest=true := indexed_stamp_range 25560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25600 : (List.range' 25600 40).all stampTest=true := indexed_stamp_range 25600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25640 : (List.range' 25640 40).all stampTest=true := indexed_stamp_range 25640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25680 : (List.range' 25680 40).all stampTest=true := indexed_stamp_range 25680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25720 : (List.range' 25720 40).all stampTest=true := indexed_stamp_range 25720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25760 : (List.range' 25760 40).all stampTest=true := indexed_stamp_range 25760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25800 : (List.range' 25800 40).all stampTest=true := indexed_stamp_range 25800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25840 : (List.range' 25840 40).all stampTest=true := indexed_stamp_range 25840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding25880 : (List.range' 25880 40).all stampTest=true := indexed_stamp_range 25880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding26 (a : Nat) (lo : 24960≤a) (hi : a<25920) : stampTest a=true := by
  by_cases s25440 : a<25440
  ·
    by_cases s25200 : a<25200
    ·
      by_cases s25080 : a<25080
      ·
        by_cases s25000 : a<25000
        ·
          exact List.all_eq_true.mp reliefstampbinding24960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25040 : a<25040
          ·
            exact List.all_eq_true.mp reliefstampbinding25000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding25040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25120 : a<25120
        ·
          exact List.all_eq_true.mp reliefstampbinding25080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25160 : a<25160
          ·
            exact List.all_eq_true.mp reliefstampbinding25120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding25160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25320 : a<25320
      ·
        by_cases s25240 : a<25240
        ·
          exact List.all_eq_true.mp reliefstampbinding25200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25280 : a<25280
          ·
            exact List.all_eq_true.mp reliefstampbinding25240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding25280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25360 : a<25360
        ·
          exact List.all_eq_true.mp reliefstampbinding25320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25400 : a<25400
          ·
            exact List.all_eq_true.mp reliefstampbinding25360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding25400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25680 : a<25680
    ·
      by_cases s25560 : a<25560
      ·
        by_cases s25480 : a<25480
        ·
          exact List.all_eq_true.mp reliefstampbinding25440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25520 : a<25520
          ·
            exact List.all_eq_true.mp reliefstampbinding25480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding25520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25600 : a<25600
        ·
          exact List.all_eq_true.mp reliefstampbinding25560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25640 : a<25640
          ·
            exact List.all_eq_true.mp reliefstampbinding25600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding25640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25800 : a<25800
      ·
        by_cases s25720 : a<25720
        ·
          exact List.all_eq_true.mp reliefstampbinding25680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25760 : a<25760
          ·
            exact List.all_eq_true.mp reliefstampbinding25720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding25760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25840 : a<25840
        ·
          exact List.all_eq_true.mp reliefstampbinding25800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25880 : a<25880
          ·
            exact List.all_eq_true.mp reliefstampbinding25840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding25880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
