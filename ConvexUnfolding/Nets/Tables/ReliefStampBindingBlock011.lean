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
theorem reliefstampbinding10560 : (List.range' 10560 40).all stampTest=true := indexed_stamp_range 10560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10600 : (List.range' 10600 40).all stampTest=true := indexed_stamp_range 10600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10640 : (List.range' 10640 40).all stampTest=true := indexed_stamp_range 10640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10680 : (List.range' 10680 40).all stampTest=true := indexed_stamp_range 10680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10720 : (List.range' 10720 40).all stampTest=true := indexed_stamp_range 10720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10760 : (List.range' 10760 40).all stampTest=true := indexed_stamp_range 10760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10800 : (List.range' 10800 40).all stampTest=true := indexed_stamp_range 10800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10840 : (List.range' 10840 40).all stampTest=true := indexed_stamp_range 10840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10880 : (List.range' 10880 40).all stampTest=true := indexed_stamp_range 10880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10920 : (List.range' 10920 40).all stampTest=true := indexed_stamp_range 10920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10960 : (List.range' 10960 40).all stampTest=true := indexed_stamp_range 10960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11000 : (List.range' 11000 40).all stampTest=true := indexed_stamp_range 11000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11040 : (List.range' 11040 40).all stampTest=true := indexed_stamp_range 11040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11080 : (List.range' 11080 40).all stampTest=true := indexed_stamp_range 11080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11120 : (List.range' 11120 40).all stampTest=true := indexed_stamp_range 11120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11160 : (List.range' 11160 40).all stampTest=true := indexed_stamp_range 11160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11200 : (List.range' 11200 40).all stampTest=true := indexed_stamp_range 11200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11240 : (List.range' 11240 40).all stampTest=true := indexed_stamp_range 11240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11280 : (List.range' 11280 40).all stampTest=true := indexed_stamp_range 11280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11320 : (List.range' 11320 40).all stampTest=true := indexed_stamp_range 11320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11360 : (List.range' 11360 40).all stampTest=true := indexed_stamp_range 11360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11400 : (List.range' 11400 40).all stampTest=true := indexed_stamp_range 11400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11440 : (List.range' 11440 40).all stampTest=true := indexed_stamp_range 11440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding11480 : (List.range' 11480 40).all stampTest=true := indexed_stamp_range 11480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding11 (a : Nat) (lo : 10560≤a) (hi : a<11520) : stampTest a=true := by
  by_cases s11040 : a<11040
  ·
    by_cases s10800 : a<10800
    ·
      by_cases s10680 : a<10680
      ·
        by_cases s10600 : a<10600
        ·
          exact List.all_eq_true.mp reliefstampbinding10560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10640 : a<10640
          ·
            exact List.all_eq_true.mp reliefstampbinding10600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding10640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10720 : a<10720
        ·
          exact List.all_eq_true.mp reliefstampbinding10680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10760 : a<10760
          ·
            exact List.all_eq_true.mp reliefstampbinding10720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding10760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s10920 : a<10920
      ·
        by_cases s10840 : a<10840
        ·
          exact List.all_eq_true.mp reliefstampbinding10800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10880 : a<10880
          ·
            exact List.all_eq_true.mp reliefstampbinding10840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding10880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10960 : a<10960
        ·
          exact List.all_eq_true.mp reliefstampbinding10920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11000 : a<11000
          ·
            exact List.all_eq_true.mp reliefstampbinding10960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding11000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s11280 : a<11280
    ·
      by_cases s11160 : a<11160
      ·
        by_cases s11080 : a<11080
        ·
          exact List.all_eq_true.mp reliefstampbinding11040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11120 : a<11120
          ·
            exact List.all_eq_true.mp reliefstampbinding11080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding11120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11200 : a<11200
        ·
          exact List.all_eq_true.mp reliefstampbinding11160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11240 : a<11240
          ·
            exact List.all_eq_true.mp reliefstampbinding11200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding11240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s11400 : a<11400
      ·
        by_cases s11320 : a<11320
        ·
          exact List.all_eq_true.mp reliefstampbinding11280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11360 : a<11360
          ·
            exact List.all_eq_true.mp reliefstampbinding11320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding11360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11440 : a<11440
        ·
          exact List.all_eq_true.mp reliefstampbinding11400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s11480 : a<11480
          ·
            exact List.all_eq_true.mp reliefstampbinding11440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding11480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
