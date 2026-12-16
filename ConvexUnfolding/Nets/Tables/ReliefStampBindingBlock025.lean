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
theorem reliefstampbinding24000 : (List.range' 24000 40).all stampTest=true := indexed_stamp_range 24000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24040 : (List.range' 24040 40).all stampTest=true := indexed_stamp_range 24040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24080 : (List.range' 24080 40).all stampTest=true := indexed_stamp_range 24080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24120 : (List.range' 24120 40).all stampTest=true := indexed_stamp_range 24120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24160 : (List.range' 24160 40).all stampTest=true := indexed_stamp_range 24160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24200 : (List.range' 24200 40).all stampTest=true := indexed_stamp_range 24200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24240 : (List.range' 24240 40).all stampTest=true := indexed_stamp_range 24240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24280 : (List.range' 24280 40).all stampTest=true := indexed_stamp_range 24280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24320 : (List.range' 24320 40).all stampTest=true := indexed_stamp_range 24320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24360 : (List.range' 24360 40).all stampTest=true := indexed_stamp_range 24360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24400 : (List.range' 24400 40).all stampTest=true := indexed_stamp_range 24400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24440 : (List.range' 24440 40).all stampTest=true := indexed_stamp_range 24440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24480 : (List.range' 24480 40).all stampTest=true := indexed_stamp_range 24480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24520 : (List.range' 24520 40).all stampTest=true := indexed_stamp_range 24520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24560 : (List.range' 24560 40).all stampTest=true := indexed_stamp_range 24560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24600 : (List.range' 24600 40).all stampTest=true := indexed_stamp_range 24600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24640 : (List.range' 24640 40).all stampTest=true := indexed_stamp_range 24640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24680 : (List.range' 24680 40).all stampTest=true := indexed_stamp_range 24680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24720 : (List.range' 24720 40).all stampTest=true := indexed_stamp_range 24720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24760 : (List.range' 24760 40).all stampTest=true := indexed_stamp_range 24760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24800 : (List.range' 24800 40).all stampTest=true := indexed_stamp_range 24800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24840 : (List.range' 24840 40).all stampTest=true := indexed_stamp_range 24840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24880 : (List.range' 24880 40).all stampTest=true := indexed_stamp_range 24880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding24920 : (List.range' 24920 40).all stampTest=true := indexed_stamp_range 24920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding25 (a : Nat) (lo : 24000≤a) (hi : a<24960) : stampTest a=true := by
  by_cases s24480 : a<24480
  ·
    by_cases s24240 : a<24240
    ·
      by_cases s24120 : a<24120
      ·
        by_cases s24040 : a<24040
        ·
          exact List.all_eq_true.mp reliefstampbinding24000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24080 : a<24080
          ·
            exact List.all_eq_true.mp reliefstampbinding24040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding24080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24160 : a<24160
        ·
          exact List.all_eq_true.mp reliefstampbinding24120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24200 : a<24200
          ·
            exact List.all_eq_true.mp reliefstampbinding24160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding24200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s24360 : a<24360
      ·
        by_cases s24280 : a<24280
        ·
          exact List.all_eq_true.mp reliefstampbinding24240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24320 : a<24320
          ·
            exact List.all_eq_true.mp reliefstampbinding24280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding24320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24400 : a<24400
        ·
          exact List.all_eq_true.mp reliefstampbinding24360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24440 : a<24440
          ·
            exact List.all_eq_true.mp reliefstampbinding24400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding24440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s24720 : a<24720
    ·
      by_cases s24600 : a<24600
      ·
        by_cases s24520 : a<24520
        ·
          exact List.all_eq_true.mp reliefstampbinding24480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24560 : a<24560
          ·
            exact List.all_eq_true.mp reliefstampbinding24520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding24560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24640 : a<24640
        ·
          exact List.all_eq_true.mp reliefstampbinding24600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24680 : a<24680
          ·
            exact List.all_eq_true.mp reliefstampbinding24640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding24680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s24840 : a<24840
      ·
        by_cases s24760 : a<24760
        ·
          exact List.all_eq_true.mp reliefstampbinding24720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24800 : a<24800
          ·
            exact List.all_eq_true.mp reliefstampbinding24760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding24800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24880 : a<24880
        ·
          exact List.all_eq_true.mp reliefstampbinding24840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24920 : a<24920
          ·
            exact List.all_eq_true.mp reliefstampbinding24880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding24920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
