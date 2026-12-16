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
theorem reliefstampbinding9600 : (List.range' 9600 40).all stampTest=true := indexed_stamp_range 9600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9640 : (List.range' 9640 40).all stampTest=true := indexed_stamp_range 9640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9680 : (List.range' 9680 40).all stampTest=true := indexed_stamp_range 9680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9720 : (List.range' 9720 40).all stampTest=true := indexed_stamp_range 9720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9760 : (List.range' 9760 40).all stampTest=true := indexed_stamp_range 9760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9800 : (List.range' 9800 40).all stampTest=true := indexed_stamp_range 9800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9840 : (List.range' 9840 40).all stampTest=true := indexed_stamp_range 9840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9880 : (List.range' 9880 40).all stampTest=true := indexed_stamp_range 9880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9920 : (List.range' 9920 40).all stampTest=true := indexed_stamp_range 9920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9960 : (List.range' 9960 40).all stampTest=true := indexed_stamp_range 9960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10000 : (List.range' 10000 40).all stampTest=true := indexed_stamp_range 10000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10040 : (List.range' 10040 40).all stampTest=true := indexed_stamp_range 10040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10080 : (List.range' 10080 40).all stampTest=true := indexed_stamp_range 10080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10120 : (List.range' 10120 40).all stampTest=true := indexed_stamp_range 10120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10160 : (List.range' 10160 40).all stampTest=true := indexed_stamp_range 10160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10200 : (List.range' 10200 40).all stampTest=true := indexed_stamp_range 10200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10240 : (List.range' 10240 40).all stampTest=true := indexed_stamp_range 10240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10280 : (List.range' 10280 40).all stampTest=true := indexed_stamp_range 10280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10320 : (List.range' 10320 40).all stampTest=true := indexed_stamp_range 10320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10360 : (List.range' 10360 40).all stampTest=true := indexed_stamp_range 10360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10400 : (List.range' 10400 40).all stampTest=true := indexed_stamp_range 10400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10440 : (List.range' 10440 40).all stampTest=true := indexed_stamp_range 10440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10480 : (List.range' 10480 40).all stampTest=true := indexed_stamp_range 10480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding10520 : (List.range' 10520 40).all stampTest=true := indexed_stamp_range 10520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding10 (a : Nat) (lo : 9600≤a) (hi : a<10560) : stampTest a=true := by
  by_cases s10080 : a<10080
  ·
    by_cases s9840 : a<9840
    ·
      by_cases s9720 : a<9720
      ·
        by_cases s9640 : a<9640
        ·
          exact List.all_eq_true.mp reliefstampbinding9600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9680 : a<9680
          ·
            exact List.all_eq_true.mp reliefstampbinding9640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding9680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9760 : a<9760
        ·
          exact List.all_eq_true.mp reliefstampbinding9720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9800 : a<9800
          ·
            exact List.all_eq_true.mp reliefstampbinding9760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding9800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s9960 : a<9960
      ·
        by_cases s9880 : a<9880
        ·
          exact List.all_eq_true.mp reliefstampbinding9840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9920 : a<9920
          ·
            exact List.all_eq_true.mp reliefstampbinding9880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding9920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10000 : a<10000
        ·
          exact List.all_eq_true.mp reliefstampbinding9960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10040 : a<10040
          ·
            exact List.all_eq_true.mp reliefstampbinding10000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding10040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s10320 : a<10320
    ·
      by_cases s10200 : a<10200
      ·
        by_cases s10120 : a<10120
        ·
          exact List.all_eq_true.mp reliefstampbinding10080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10160 : a<10160
          ·
            exact List.all_eq_true.mp reliefstampbinding10120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding10160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10240 : a<10240
        ·
          exact List.all_eq_true.mp reliefstampbinding10200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10280 : a<10280
          ·
            exact List.all_eq_true.mp reliefstampbinding10240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding10280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s10440 : a<10440
      ·
        by_cases s10360 : a<10360
        ·
          exact List.all_eq_true.mp reliefstampbinding10320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10400 : a<10400
          ·
            exact List.all_eq_true.mp reliefstampbinding10360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding10400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10480 : a<10480
        ·
          exact List.all_eq_true.mp reliefstampbinding10440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10520 : a<10520
          ·
            exact List.all_eq_true.mp reliefstampbinding10480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding10520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
