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
theorem reliefstampbinding8640 : (List.range' 8640 40).all stampTest=true := indexed_stamp_range 8640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8680 : (List.range' 8680 40).all stampTest=true := indexed_stamp_range 8680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8720 : (List.range' 8720 40).all stampTest=true := indexed_stamp_range 8720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8760 : (List.range' 8760 40).all stampTest=true := indexed_stamp_range 8760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8800 : (List.range' 8800 40).all stampTest=true := indexed_stamp_range 8800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8840 : (List.range' 8840 40).all stampTest=true := indexed_stamp_range 8840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8880 : (List.range' 8880 40).all stampTest=true := indexed_stamp_range 8880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8920 : (List.range' 8920 40).all stampTest=true := indexed_stamp_range 8920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding8960 : (List.range' 8960 40).all stampTest=true := indexed_stamp_range 8960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9000 : (List.range' 9000 40).all stampTest=true := indexed_stamp_range 9000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9040 : (List.range' 9040 40).all stampTest=true := indexed_stamp_range 9040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9080 : (List.range' 9080 40).all stampTest=true := indexed_stamp_range 9080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9120 : (List.range' 9120 40).all stampTest=true := indexed_stamp_range 9120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9160 : (List.range' 9160 40).all stampTest=true := indexed_stamp_range 9160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9200 : (List.range' 9200 40).all stampTest=true := indexed_stamp_range 9200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9240 : (List.range' 9240 40).all stampTest=true := indexed_stamp_range 9240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9280 : (List.range' 9280 40).all stampTest=true := indexed_stamp_range 9280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9320 : (List.range' 9320 40).all stampTest=true := indexed_stamp_range 9320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9360 : (List.range' 9360 40).all stampTest=true := indexed_stamp_range 9360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9400 : (List.range' 9400 40).all stampTest=true := indexed_stamp_range 9400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9440 : (List.range' 9440 40).all stampTest=true := indexed_stamp_range 9440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9480 : (List.range' 9480 40).all stampTest=true := indexed_stamp_range 9480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9520 : (List.range' 9520 40).all stampTest=true := indexed_stamp_range 9520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding9560 : (List.range' 9560 40).all stampTest=true := indexed_stamp_range 9560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding9 (a : Nat) (lo : 8640≤a) (hi : a<9600) : stampTest a=true := by
  by_cases s9120 : a<9120
  ·
    by_cases s8880 : a<8880
    ·
      by_cases s8760 : a<8760
      ·
        by_cases s8680 : a<8680
        ·
          exact List.all_eq_true.mp reliefstampbinding8640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8720 : a<8720
          ·
            exact List.all_eq_true.mp reliefstampbinding8680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding8720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8800 : a<8800
        ·
          exact List.all_eq_true.mp reliefstampbinding8760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8840 : a<8840
          ·
            exact List.all_eq_true.mp reliefstampbinding8800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding8840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s9000 : a<9000
      ·
        by_cases s8920 : a<8920
        ·
          exact List.all_eq_true.mp reliefstampbinding8880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8960 : a<8960
          ·
            exact List.all_eq_true.mp reliefstampbinding8920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding8960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9040 : a<9040
        ·
          exact List.all_eq_true.mp reliefstampbinding9000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9080 : a<9080
          ·
            exact List.all_eq_true.mp reliefstampbinding9040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding9080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s9360 : a<9360
    ·
      by_cases s9240 : a<9240
      ·
        by_cases s9160 : a<9160
        ·
          exact List.all_eq_true.mp reliefstampbinding9120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9200 : a<9200
          ·
            exact List.all_eq_true.mp reliefstampbinding9160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding9200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9280 : a<9280
        ·
          exact List.all_eq_true.mp reliefstampbinding9240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9320 : a<9320
          ·
            exact List.all_eq_true.mp reliefstampbinding9280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding9320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s9480 : a<9480
      ·
        by_cases s9400 : a<9400
        ·
          exact List.all_eq_true.mp reliefstampbinding9360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9440 : a<9440
          ·
            exact List.all_eq_true.mp reliefstampbinding9400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding9440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9520 : a<9520
        ·
          exact List.all_eq_true.mp reliefstampbinding9480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9560 : a<9560
          ·
            exact List.all_eq_true.mp reliefstampbinding9520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding9560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
