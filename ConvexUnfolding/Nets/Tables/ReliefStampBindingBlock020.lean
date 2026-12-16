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
theorem reliefstampbinding19200 : (List.range' 19200 40).all stampTest=true := indexed_stamp_range 19200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19240 : (List.range' 19240 40).all stampTest=true := indexed_stamp_range 19240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19280 : (List.range' 19280 40).all stampTest=true := indexed_stamp_range 19280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19320 : (List.range' 19320 40).all stampTest=true := indexed_stamp_range 19320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19360 : (List.range' 19360 40).all stampTest=true := indexed_stamp_range 19360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19400 : (List.range' 19400 40).all stampTest=true := indexed_stamp_range 19400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19440 : (List.range' 19440 40).all stampTest=true := indexed_stamp_range 19440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19480 : (List.range' 19480 40).all stampTest=true := indexed_stamp_range 19480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19520 : (List.range' 19520 40).all stampTest=true := indexed_stamp_range 19520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19560 : (List.range' 19560 40).all stampTest=true := indexed_stamp_range 19560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19600 : (List.range' 19600 40).all stampTest=true := indexed_stamp_range 19600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19640 : (List.range' 19640 40).all stampTest=true := indexed_stamp_range 19640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19680 : (List.range' 19680 40).all stampTest=true := indexed_stamp_range 19680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19720 : (List.range' 19720 40).all stampTest=true := indexed_stamp_range 19720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19760 : (List.range' 19760 40).all stampTest=true := indexed_stamp_range 19760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19800 : (List.range' 19800 40).all stampTest=true := indexed_stamp_range 19800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19840 : (List.range' 19840 40).all stampTest=true := indexed_stamp_range 19840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19880 : (List.range' 19880 40).all stampTest=true := indexed_stamp_range 19880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19920 : (List.range' 19920 40).all stampTest=true := indexed_stamp_range 19920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding19960 : (List.range' 19960 40).all stampTest=true := indexed_stamp_range 19960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20000 : (List.range' 20000 40).all stampTest=true := indexed_stamp_range 20000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20040 : (List.range' 20040 40).all stampTest=true := indexed_stamp_range 20040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20080 : (List.range' 20080 40).all stampTest=true := indexed_stamp_range 20080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding20120 : (List.range' 20120 40).all stampTest=true := indexed_stamp_range 20120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding20 (a : Nat) (lo : 19200≤a) (hi : a<20160) : stampTest a=true := by
  by_cases s19680 : a<19680
  ·
    by_cases s19440 : a<19440
    ·
      by_cases s19320 : a<19320
      ·
        by_cases s19240 : a<19240
        ·
          exact List.all_eq_true.mp reliefstampbinding19200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19280 : a<19280
          ·
            exact List.all_eq_true.mp reliefstampbinding19240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding19280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19360 : a<19360
        ·
          exact List.all_eq_true.mp reliefstampbinding19320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19400 : a<19400
          ·
            exact List.all_eq_true.mp reliefstampbinding19360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding19400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19560 : a<19560
      ·
        by_cases s19480 : a<19480
        ·
          exact List.all_eq_true.mp reliefstampbinding19440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19520 : a<19520
          ·
            exact List.all_eq_true.mp reliefstampbinding19480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding19520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19600 : a<19600
        ·
          exact List.all_eq_true.mp reliefstampbinding19560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19640 : a<19640
          ·
            exact List.all_eq_true.mp reliefstampbinding19600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding19640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s19920 : a<19920
    ·
      by_cases s19800 : a<19800
      ·
        by_cases s19720 : a<19720
        ·
          exact List.all_eq_true.mp reliefstampbinding19680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19760 : a<19760
          ·
            exact List.all_eq_true.mp reliefstampbinding19720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding19760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19840 : a<19840
        ·
          exact List.all_eq_true.mp reliefstampbinding19800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19880 : a<19880
          ·
            exact List.all_eq_true.mp reliefstampbinding19840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding19880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20040 : a<20040
      ·
        by_cases s19960 : a<19960
        ·
          exact List.all_eq_true.mp reliefstampbinding19920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20000 : a<20000
          ·
            exact List.all_eq_true.mp reliefstampbinding19960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding20000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20080 : a<20080
        ·
          exact List.all_eq_true.mp reliefstampbinding20040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20120 : a<20120
          ·
            exact List.all_eq_true.mp reliefstampbinding20080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding20120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
