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
theorem reliefstampbinding30720 : (List.range' 30720 40).all stampTest=true := indexed_stamp_range 30720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30760 : (List.range' 30760 40).all stampTest=true := indexed_stamp_range 30760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30800 : (List.range' 30800 40).all stampTest=true := indexed_stamp_range 30800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30840 : (List.range' 30840 40).all stampTest=true := indexed_stamp_range 30840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30880 : (List.range' 30880 40).all stampTest=true := indexed_stamp_range 30880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30920 : (List.range' 30920 40).all stampTest=true := indexed_stamp_range 30920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30960 : (List.range' 30960 40).all stampTest=true := indexed_stamp_range 30960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31000 : (List.range' 31000 40).all stampTest=true := indexed_stamp_range 31000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31040 : (List.range' 31040 40).all stampTest=true := indexed_stamp_range 31040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31080 : (List.range' 31080 40).all stampTest=true := indexed_stamp_range 31080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31120 : (List.range' 31120 40).all stampTest=true := indexed_stamp_range 31120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31160 : (List.range' 31160 40).all stampTest=true := indexed_stamp_range 31160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31200 : (List.range' 31200 40).all stampTest=true := indexed_stamp_range 31200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31240 : (List.range' 31240 40).all stampTest=true := indexed_stamp_range 31240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31280 : (List.range' 31280 40).all stampTest=true := indexed_stamp_range 31280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31320 : (List.range' 31320 40).all stampTest=true := indexed_stamp_range 31320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31360 : (List.range' 31360 40).all stampTest=true := indexed_stamp_range 31360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31400 : (List.range' 31400 40).all stampTest=true := indexed_stamp_range 31400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31440 : (List.range' 31440 40).all stampTest=true := indexed_stamp_range 31440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31480 : (List.range' 31480 40).all stampTest=true := indexed_stamp_range 31480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31520 : (List.range' 31520 40).all stampTest=true := indexed_stamp_range 31520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31560 : (List.range' 31560 40).all stampTest=true := indexed_stamp_range 31560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31600 : (List.range' 31600 40).all stampTest=true := indexed_stamp_range 31600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31640 : (List.range' 31640 40).all stampTest=true := indexed_stamp_range 31640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding32 (a : Nat) (lo : 30720≤a) (hi : a<31680) : stampTest a=true := by
  by_cases s31200 : a<31200
  ·
    by_cases s30960 : a<30960
    ·
      by_cases s30840 : a<30840
      ·
        by_cases s30760 : a<30760
        ·
          exact List.all_eq_true.mp reliefstampbinding30720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30800 : a<30800
          ·
            exact List.all_eq_true.mp reliefstampbinding30760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding30800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30880 : a<30880
        ·
          exact List.all_eq_true.mp reliefstampbinding30840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30920 : a<30920
          ·
            exact List.all_eq_true.mp reliefstampbinding30880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding30920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31080 : a<31080
      ·
        by_cases s31000 : a<31000
        ·
          exact List.all_eq_true.mp reliefstampbinding30960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31040 : a<31040
          ·
            exact List.all_eq_true.mp reliefstampbinding31000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding31040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31120 : a<31120
        ·
          exact List.all_eq_true.mp reliefstampbinding31080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31160 : a<31160
          ·
            exact List.all_eq_true.mp reliefstampbinding31120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding31160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31440 : a<31440
    ·
      by_cases s31320 : a<31320
      ·
        by_cases s31240 : a<31240
        ·
          exact List.all_eq_true.mp reliefstampbinding31200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31280 : a<31280
          ·
            exact List.all_eq_true.mp reliefstampbinding31240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding31280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31360 : a<31360
        ·
          exact List.all_eq_true.mp reliefstampbinding31320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31400 : a<31400
          ·
            exact List.all_eq_true.mp reliefstampbinding31360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding31400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31560 : a<31560
      ·
        by_cases s31480 : a<31480
        ·
          exact List.all_eq_true.mp reliefstampbinding31440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31520 : a<31520
          ·
            exact List.all_eq_true.mp reliefstampbinding31480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding31520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31600 : a<31600
        ·
          exact List.all_eq_true.mp reliefstampbinding31560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31640 : a<31640
          ·
            exact List.all_eq_true.mp reliefstampbinding31600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding31640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
