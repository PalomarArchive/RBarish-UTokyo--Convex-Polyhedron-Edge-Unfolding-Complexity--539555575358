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
theorem reliefstampbinding33600 : (List.range' 33600 40).all stampTest=true := indexed_stamp_range 33600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33640 : (List.range' 33640 40).all stampTest=true := indexed_stamp_range 33640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33680 : (List.range' 33680 40).all stampTest=true := indexed_stamp_range 33680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33720 : (List.range' 33720 40).all stampTest=true := indexed_stamp_range 33720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33760 : (List.range' 33760 40).all stampTest=true := indexed_stamp_range 33760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33800 : (List.range' 33800 40).all stampTest=true := indexed_stamp_range 33800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33840 : (List.range' 33840 40).all stampTest=true := indexed_stamp_range 33840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33880 : (List.range' 33880 40).all stampTest=true := indexed_stamp_range 33880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33920 : (List.range' 33920 40).all stampTest=true := indexed_stamp_range 33920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding33960 : (List.range' 33960 40).all stampTest=true := indexed_stamp_range 33960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34000 : (List.range' 34000 40).all stampTest=true := indexed_stamp_range 34000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34040 : (List.range' 34040 40).all stampTest=true := indexed_stamp_range 34040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34080 : (List.range' 34080 40).all stampTest=true := indexed_stamp_range 34080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34120 : (List.range' 34120 40).all stampTest=true := indexed_stamp_range 34120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34160 : (List.range' 34160 40).all stampTest=true := indexed_stamp_range 34160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34200 : (List.range' 34200 40).all stampTest=true := indexed_stamp_range 34200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34240 : (List.range' 34240 40).all stampTest=true := indexed_stamp_range 34240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34280 : (List.range' 34280 40).all stampTest=true := indexed_stamp_range 34280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34320 : (List.range' 34320 40).all stampTest=true := indexed_stamp_range 34320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34360 : (List.range' 34360 40).all stampTest=true := indexed_stamp_range 34360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34400 : (List.range' 34400 40).all stampTest=true := indexed_stamp_range 34400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34440 : (List.range' 34440 40).all stampTest=true := indexed_stamp_range 34440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34480 : (List.range' 34480 40).all stampTest=true := indexed_stamp_range 34480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34520 : (List.range' 34520 40).all stampTest=true := indexed_stamp_range 34520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding35 (a : Nat) (lo : 33600≤a) (hi : a<34560) : stampTest a=true := by
  by_cases s34080 : a<34080
  ·
    by_cases s33840 : a<33840
    ·
      by_cases s33720 : a<33720
      ·
        by_cases s33640 : a<33640
        ·
          exact List.all_eq_true.mp reliefstampbinding33600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33680 : a<33680
          ·
            exact List.all_eq_true.mp reliefstampbinding33640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding33680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33760 : a<33760
        ·
          exact List.all_eq_true.mp reliefstampbinding33720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33800 : a<33800
          ·
            exact List.all_eq_true.mp reliefstampbinding33760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding33800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33960 : a<33960
      ·
        by_cases s33880 : a<33880
        ·
          exact List.all_eq_true.mp reliefstampbinding33840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33920 : a<33920
          ·
            exact List.all_eq_true.mp reliefstampbinding33880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding33920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34000 : a<34000
        ·
          exact List.all_eq_true.mp reliefstampbinding33960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34040 : a<34040
          ·
            exact List.all_eq_true.mp reliefstampbinding34000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding34040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s34320 : a<34320
    ·
      by_cases s34200 : a<34200
      ·
        by_cases s34120 : a<34120
        ·
          exact List.all_eq_true.mp reliefstampbinding34080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34160 : a<34160
          ·
            exact List.all_eq_true.mp reliefstampbinding34120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding34160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34240 : a<34240
        ·
          exact List.all_eq_true.mp reliefstampbinding34200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34280 : a<34280
          ·
            exact List.all_eq_true.mp reliefstampbinding34240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding34280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s34440 : a<34440
      ·
        by_cases s34360 : a<34360
        ·
          exact List.all_eq_true.mp reliefstampbinding34320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34400 : a<34400
          ·
            exact List.all_eq_true.mp reliefstampbinding34360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding34400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34480 : a<34480
        ·
          exact List.all_eq_true.mp reliefstampbinding34440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34520 : a<34520
          ·
            exact List.all_eq_true.mp reliefstampbinding34480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding34520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
