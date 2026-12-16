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
theorem reliefstampbinding32640 : (List.range' 32640 40).all stampTest=true := indexed_stamp_range 32640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32680 : (List.range' 32680 40).all stampTest=true := indexed_stamp_range 32680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32720 : (List.range' 32720 40).all stampTest=true := indexed_stamp_range 32720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32760 : (List.range' 32760 40).all stampTest=true := indexed_stamp_range 32760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32800 : (List.range' 32800 40).all stampTest=true := indexed_stamp_range 32800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32840 : (List.range' 32840 40).all stampTest=true := indexed_stamp_range 32840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32880 : (List.range' 32880 40).all stampTest=true := indexed_stamp_range 32880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32920 : (List.range' 32920 40).all stampTest=true := indexed_stamp_range 32920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32960 : (List.range' 32960 40).all stampTest=true := indexed_stamp_range 32960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33000 : (List.range' 33000 40).all stampTest=true := indexed_stamp_range 33000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33040 : (List.range' 33040 40).all stampTest=true := indexed_stamp_range 33040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33080 : (List.range' 33080 40).all stampTest=true := indexed_stamp_range 33080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33120 : (List.range' 33120 40).all stampTest=true := indexed_stamp_range 33120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33160 : (List.range' 33160 40).all stampTest=true := indexed_stamp_range 33160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33200 : (List.range' 33200 40).all stampTest=true := indexed_stamp_range 33200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33240 : (List.range' 33240 40).all stampTest=true := indexed_stamp_range 33240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33280 : (List.range' 33280 40).all stampTest=true := indexed_stamp_range 33280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33320 : (List.range' 33320 40).all stampTest=true := indexed_stamp_range 33320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33360 : (List.range' 33360 40).all stampTest=true := indexed_stamp_range 33360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33400 : (List.range' 33400 40).all stampTest=true := indexed_stamp_range 33400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33440 : (List.range' 33440 40).all stampTest=true := indexed_stamp_range 33440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33480 : (List.range' 33480 40).all stampTest=true := indexed_stamp_range 33480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33520 : (List.range' 33520 40).all stampTest=true := indexed_stamp_range 33520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33560 : (List.range' 33560 40).all stampTest=true := indexed_stamp_range 33560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding34 (a : Nat) (lo : 32640≤a) (hi : a<33600) : stampTest a=true := by
  by_cases s33120 : a<33120
  ·
    by_cases s32880 : a<32880
    ·
      by_cases s32760 : a<32760
      ·
        by_cases s32680 : a<32680
        ·
          exact List.all_eq_true.mp reliefstampbinding32640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32720 : a<32720
          ·
            exact List.all_eq_true.mp reliefstampbinding32680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding32720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32800 : a<32800
        ·
          exact List.all_eq_true.mp reliefstampbinding32760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32840 : a<32840
          ·
            exact List.all_eq_true.mp reliefstampbinding32800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding32840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33000 : a<33000
      ·
        by_cases s32920 : a<32920
        ·
          exact List.all_eq_true.mp reliefstampbinding32880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32960 : a<32960
          ·
            exact List.all_eq_true.mp reliefstampbinding32920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding32960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33040 : a<33040
        ·
          exact List.all_eq_true.mp reliefstampbinding33000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33080 : a<33080
          ·
            exact List.all_eq_true.mp reliefstampbinding33040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding33080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33360 : a<33360
    ·
      by_cases s33240 : a<33240
      ·
        by_cases s33160 : a<33160
        ·
          exact List.all_eq_true.mp reliefstampbinding33120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33200 : a<33200
          ·
            exact List.all_eq_true.mp reliefstampbinding33160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding33200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33280 : a<33280
        ·
          exact List.all_eq_true.mp reliefstampbinding33240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33320 : a<33320
          ·
            exact List.all_eq_true.mp reliefstampbinding33280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding33320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33480 : a<33480
      ·
        by_cases s33400 : a<33400
        ·
          exact List.all_eq_true.mp reliefstampbinding33360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33440 : a<33440
          ·
            exact List.all_eq_true.mp reliefstampbinding33400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding33440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33520 : a<33520
        ·
          exact List.all_eq_true.mp reliefstampbinding33480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33560 : a<33560
          ·
            exact List.all_eq_true.mp reliefstampbinding33520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding33560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
