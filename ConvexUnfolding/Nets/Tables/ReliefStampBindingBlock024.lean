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
theorem reliefstampbinding23040 : (List.range' 23040 40).all stampTest=true := indexed_stamp_range 23040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23080 : (List.range' 23080 40).all stampTest=true := indexed_stamp_range 23080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23120 : (List.range' 23120 40).all stampTest=true := indexed_stamp_range 23120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23160 : (List.range' 23160 40).all stampTest=true := indexed_stamp_range 23160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23200 : (List.range' 23200 40).all stampTest=true := indexed_stamp_range 23200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23240 : (List.range' 23240 40).all stampTest=true := indexed_stamp_range 23240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23280 : (List.range' 23280 40).all stampTest=true := indexed_stamp_range 23280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23320 : (List.range' 23320 40).all stampTest=true := indexed_stamp_range 23320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23360 : (List.range' 23360 40).all stampTest=true := indexed_stamp_range 23360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23400 : (List.range' 23400 40).all stampTest=true := indexed_stamp_range 23400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23440 : (List.range' 23440 40).all stampTest=true := indexed_stamp_range 23440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23480 : (List.range' 23480 40).all stampTest=true := indexed_stamp_range 23480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23520 : (List.range' 23520 40).all stampTest=true := indexed_stamp_range 23520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23560 : (List.range' 23560 40).all stampTest=true := indexed_stamp_range 23560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23600 : (List.range' 23600 40).all stampTest=true := indexed_stamp_range 23600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23640 : (List.range' 23640 40).all stampTest=true := indexed_stamp_range 23640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23680 : (List.range' 23680 40).all stampTest=true := indexed_stamp_range 23680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23720 : (List.range' 23720 40).all stampTest=true := indexed_stamp_range 23720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23760 : (List.range' 23760 40).all stampTest=true := indexed_stamp_range 23760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23800 : (List.range' 23800 40).all stampTest=true := indexed_stamp_range 23800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23840 : (List.range' 23840 40).all stampTest=true := indexed_stamp_range 23840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23880 : (List.range' 23880 40).all stampTest=true := indexed_stamp_range 23880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23920 : (List.range' 23920 40).all stampTest=true := indexed_stamp_range 23920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23960 : (List.range' 23960 40).all stampTest=true := indexed_stamp_range 23960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding24 (a : Nat) (lo : 23040≤a) (hi : a<24000) : stampTest a=true := by
  by_cases s23520 : a<23520
  ·
    by_cases s23280 : a<23280
    ·
      by_cases s23160 : a<23160
      ·
        by_cases s23080 : a<23080
        ·
          exact List.all_eq_true.mp reliefstampbinding23040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23120 : a<23120
          ·
            exact List.all_eq_true.mp reliefstampbinding23080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding23120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23200 : a<23200
        ·
          exact List.all_eq_true.mp reliefstampbinding23160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23240 : a<23240
          ·
            exact List.all_eq_true.mp reliefstampbinding23200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding23240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23400 : a<23400
      ·
        by_cases s23320 : a<23320
        ·
          exact List.all_eq_true.mp reliefstampbinding23280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23360 : a<23360
          ·
            exact List.all_eq_true.mp reliefstampbinding23320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding23360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23440 : a<23440
        ·
          exact List.all_eq_true.mp reliefstampbinding23400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23480 : a<23480
          ·
            exact List.all_eq_true.mp reliefstampbinding23440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding23480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s23760 : a<23760
    ·
      by_cases s23640 : a<23640
      ·
        by_cases s23560 : a<23560
        ·
          exact List.all_eq_true.mp reliefstampbinding23520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23600 : a<23600
          ·
            exact List.all_eq_true.mp reliefstampbinding23560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding23600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23680 : a<23680
        ·
          exact List.all_eq_true.mp reliefstampbinding23640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23720 : a<23720
          ·
            exact List.all_eq_true.mp reliefstampbinding23680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding23720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23880 : a<23880
      ·
        by_cases s23800 : a<23800
        ·
          exact List.all_eq_true.mp reliefstampbinding23760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23840 : a<23840
          ·
            exact List.all_eq_true.mp reliefstampbinding23800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding23840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23920 : a<23920
        ·
          exact List.all_eq_true.mp reliefstampbinding23880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23960 : a<23960
          ·
            exact List.all_eq_true.mp reliefstampbinding23920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding23960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
