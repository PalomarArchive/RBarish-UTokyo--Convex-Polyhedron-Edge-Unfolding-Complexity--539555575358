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
theorem reliefstampbinding17280 : (List.range' 17280 40).all stampTest=true := indexed_stamp_range 17280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17320 : (List.range' 17320 40).all stampTest=true := indexed_stamp_range 17320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17360 : (List.range' 17360 40).all stampTest=true := indexed_stamp_range 17360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17400 : (List.range' 17400 40).all stampTest=true := indexed_stamp_range 17400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17440 : (List.range' 17440 40).all stampTest=true := indexed_stamp_range 17440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17480 : (List.range' 17480 40).all stampTest=true := indexed_stamp_range 17480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17520 : (List.range' 17520 40).all stampTest=true := indexed_stamp_range 17520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17560 : (List.range' 17560 40).all stampTest=true := indexed_stamp_range 17560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17600 : (List.range' 17600 40).all stampTest=true := indexed_stamp_range 17600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17640 : (List.range' 17640 40).all stampTest=true := indexed_stamp_range 17640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17680 : (List.range' 17680 40).all stampTest=true := indexed_stamp_range 17680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17720 : (List.range' 17720 40).all stampTest=true := indexed_stamp_range 17720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17760 : (List.range' 17760 40).all stampTest=true := indexed_stamp_range 17760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17800 : (List.range' 17800 40).all stampTest=true := indexed_stamp_range 17800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17840 : (List.range' 17840 40).all stampTest=true := indexed_stamp_range 17840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17880 : (List.range' 17880 40).all stampTest=true := indexed_stamp_range 17880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17920 : (List.range' 17920 40).all stampTest=true := indexed_stamp_range 17920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding17960 : (List.range' 17960 40).all stampTest=true := indexed_stamp_range 17960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18000 : (List.range' 18000 40).all stampTest=true := indexed_stamp_range 18000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18040 : (List.range' 18040 40).all stampTest=true := indexed_stamp_range 18040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18080 : (List.range' 18080 40).all stampTest=true := indexed_stamp_range 18080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18120 : (List.range' 18120 40).all stampTest=true := indexed_stamp_range 18120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18160 : (List.range' 18160 40).all stampTest=true := indexed_stamp_range 18160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding18200 : (List.range' 18200 40).all stampTest=true := indexed_stamp_range 18200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding18 (a : Nat) (lo : 17280≤a) (hi : a<18240) : stampTest a=true := by
  by_cases s17760 : a<17760
  ·
    by_cases s17520 : a<17520
    ·
      by_cases s17400 : a<17400
      ·
        by_cases s17320 : a<17320
        ·
          exact List.all_eq_true.mp reliefstampbinding17280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17360 : a<17360
          ·
            exact List.all_eq_true.mp reliefstampbinding17320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding17360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17440 : a<17440
        ·
          exact List.all_eq_true.mp reliefstampbinding17400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17480 : a<17480
          ·
            exact List.all_eq_true.mp reliefstampbinding17440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding17480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s17640 : a<17640
      ·
        by_cases s17560 : a<17560
        ·
          exact List.all_eq_true.mp reliefstampbinding17520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17600 : a<17600
          ·
            exact List.all_eq_true.mp reliefstampbinding17560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding17600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17680 : a<17680
        ·
          exact List.all_eq_true.mp reliefstampbinding17640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17720 : a<17720
          ·
            exact List.all_eq_true.mp reliefstampbinding17680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding17720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s18000 : a<18000
    ·
      by_cases s17880 : a<17880
      ·
        by_cases s17800 : a<17800
        ·
          exact List.all_eq_true.mp reliefstampbinding17760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17840 : a<17840
          ·
            exact List.all_eq_true.mp reliefstampbinding17800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding17840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17920 : a<17920
        ·
          exact List.all_eq_true.mp reliefstampbinding17880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s17960 : a<17960
          ·
            exact List.all_eq_true.mp reliefstampbinding17920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding17960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18120 : a<18120
      ·
        by_cases s18040 : a<18040
        ·
          exact List.all_eq_true.mp reliefstampbinding18000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18080 : a<18080
          ·
            exact List.all_eq_true.mp reliefstampbinding18040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding18080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18160 : a<18160
        ·
          exact List.all_eq_true.mp reliefstampbinding18120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s18200 : a<18200
          ·
            exact List.all_eq_true.mp reliefstampbinding18160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding18200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
