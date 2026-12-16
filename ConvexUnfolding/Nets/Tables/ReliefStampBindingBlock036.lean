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
theorem reliefstampbinding34560 : (List.range' 34560 40).all stampTest=true := indexed_stamp_range 34560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34600 : (List.range' 34600 40).all stampTest=true := indexed_stamp_range 34600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34640 : (List.range' 34640 40).all stampTest=true := indexed_stamp_range 34640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34680 : (List.range' 34680 40).all stampTest=true := indexed_stamp_range 34680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34720 : (List.range' 34720 40).all stampTest=true := indexed_stamp_range 34720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34760 : (List.range' 34760 40).all stampTest=true := indexed_stamp_range 34760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34800 : (List.range' 34800 40).all stampTest=true := indexed_stamp_range 34800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34840 : (List.range' 34840 40).all stampTest=true := indexed_stamp_range 34840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34880 : (List.range' 34880 40).all stampTest=true := indexed_stamp_range 34880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34920 : (List.range' 34920 40).all stampTest=true := indexed_stamp_range 34920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding34960 : (List.range' 34960 40).all stampTest=true := indexed_stamp_range 34960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35000 : (List.range' 35000 40).all stampTest=true := indexed_stamp_range 35000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35040 : (List.range' 35040 40).all stampTest=true := indexed_stamp_range 35040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35080 : (List.range' 35080 40).all stampTest=true := indexed_stamp_range 35080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35120 : (List.range' 35120 40).all stampTest=true := indexed_stamp_range 35120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35160 : (List.range' 35160 40).all stampTest=true := indexed_stamp_range 35160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35200 : (List.range' 35200 40).all stampTest=true := indexed_stamp_range 35200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35240 : (List.range' 35240 40).all stampTest=true := indexed_stamp_range 35240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35280 : (List.range' 35280 40).all stampTest=true := indexed_stamp_range 35280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35320 : (List.range' 35320 40).all stampTest=true := indexed_stamp_range 35320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35360 : (List.range' 35360 40).all stampTest=true := indexed_stamp_range 35360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35400 : (List.range' 35400 40).all stampTest=true := indexed_stamp_range 35400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35440 : (List.range' 35440 40).all stampTest=true := indexed_stamp_range 35440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding35480 : (List.range' 35480 40).all stampTest=true := indexed_stamp_range 35480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding36 (a : Nat) (lo : 34560≤a) (hi : a<35520) : stampTest a=true := by
  by_cases s35040 : a<35040
  ·
    by_cases s34800 : a<34800
    ·
      by_cases s34680 : a<34680
      ·
        by_cases s34600 : a<34600
        ·
          exact List.all_eq_true.mp reliefstampbinding34560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34640 : a<34640
          ·
            exact List.all_eq_true.mp reliefstampbinding34600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding34640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34720 : a<34720
        ·
          exact List.all_eq_true.mp reliefstampbinding34680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34760 : a<34760
          ·
            exact List.all_eq_true.mp reliefstampbinding34720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding34760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s34920 : a<34920
      ·
        by_cases s34840 : a<34840
        ·
          exact List.all_eq_true.mp reliefstampbinding34800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s34880 : a<34880
          ·
            exact List.all_eq_true.mp reliefstampbinding34840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding34880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34960 : a<34960
        ·
          exact List.all_eq_true.mp reliefstampbinding34920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35000 : a<35000
          ·
            exact List.all_eq_true.mp reliefstampbinding34960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding35000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s35280 : a<35280
    ·
      by_cases s35160 : a<35160
      ·
        by_cases s35080 : a<35080
        ·
          exact List.all_eq_true.mp reliefstampbinding35040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35120 : a<35120
          ·
            exact List.all_eq_true.mp reliefstampbinding35080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding35120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35200 : a<35200
        ·
          exact List.all_eq_true.mp reliefstampbinding35160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35240 : a<35240
          ·
            exact List.all_eq_true.mp reliefstampbinding35200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding35240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s35400 : a<35400
      ·
        by_cases s35320 : a<35320
        ·
          exact List.all_eq_true.mp reliefstampbinding35280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35360 : a<35360
          ·
            exact List.all_eq_true.mp reliefstampbinding35320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding35360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35440 : a<35440
        ·
          exact List.all_eq_true.mp reliefstampbinding35400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35480 : a<35480
          ·
            exact List.all_eq_true.mp reliefstampbinding35440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding35480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
