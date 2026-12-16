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
theorem reliefstampbinding31680 : (List.range' 31680 40).all stampTest=true := indexed_stamp_range 31680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31720 : (List.range' 31720 40).all stampTest=true := indexed_stamp_range 31720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31760 : (List.range' 31760 40).all stampTest=true := indexed_stamp_range 31760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31800 : (List.range' 31800 40).all stampTest=true := indexed_stamp_range 31800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31840 : (List.range' 31840 40).all stampTest=true := indexed_stamp_range 31840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31880 : (List.range' 31880 40).all stampTest=true := indexed_stamp_range 31880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31920 : (List.range' 31920 40).all stampTest=true := indexed_stamp_range 31920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding31960 : (List.range' 31960 40).all stampTest=true := indexed_stamp_range 31960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32000 : (List.range' 32000 40).all stampTest=true := indexed_stamp_range 32000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32040 : (List.range' 32040 40).all stampTest=true := indexed_stamp_range 32040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32080 : (List.range' 32080 40).all stampTest=true := indexed_stamp_range 32080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32120 : (List.range' 32120 40).all stampTest=true := indexed_stamp_range 32120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32160 : (List.range' 32160 40).all stampTest=true := indexed_stamp_range 32160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32200 : (List.range' 32200 40).all stampTest=true := indexed_stamp_range 32200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32240 : (List.range' 32240 40).all stampTest=true := indexed_stamp_range 32240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32280 : (List.range' 32280 40).all stampTest=true := indexed_stamp_range 32280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32320 : (List.range' 32320 40).all stampTest=true := indexed_stamp_range 32320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32360 : (List.range' 32360 40).all stampTest=true := indexed_stamp_range 32360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32400 : (List.range' 32400 40).all stampTest=true := indexed_stamp_range 32400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32440 : (List.range' 32440 40).all stampTest=true := indexed_stamp_range 32440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32480 : (List.range' 32480 40).all stampTest=true := indexed_stamp_range 32480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32520 : (List.range' 32520 40).all stampTest=true := indexed_stamp_range 32520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32560 : (List.range' 32560 40).all stampTest=true := indexed_stamp_range 32560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding32600 : (List.range' 32600 40).all stampTest=true := indexed_stamp_range 32600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding33 (a : Nat) (lo : 31680≤a) (hi : a<32640) : stampTest a=true := by
  by_cases s32160 : a<32160
  ·
    by_cases s31920 : a<31920
    ·
      by_cases s31800 : a<31800
      ·
        by_cases s31720 : a<31720
        ·
          exact List.all_eq_true.mp reliefstampbinding31680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31760 : a<31760
          ·
            exact List.all_eq_true.mp reliefstampbinding31720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding31760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31840 : a<31840
        ·
          exact List.all_eq_true.mp reliefstampbinding31800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31880 : a<31880
          ·
            exact List.all_eq_true.mp reliefstampbinding31840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding31880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32040 : a<32040
      ·
        by_cases s31960 : a<31960
        ·
          exact List.all_eq_true.mp reliefstampbinding31920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32000 : a<32000
          ·
            exact List.all_eq_true.mp reliefstampbinding31960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding32000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32080 : a<32080
        ·
          exact List.all_eq_true.mp reliefstampbinding32040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32120 : a<32120
          ·
            exact List.all_eq_true.mp reliefstampbinding32080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding32120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32400 : a<32400
    ·
      by_cases s32280 : a<32280
      ·
        by_cases s32200 : a<32200
        ·
          exact List.all_eq_true.mp reliefstampbinding32160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32240 : a<32240
          ·
            exact List.all_eq_true.mp reliefstampbinding32200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding32240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32320 : a<32320
        ·
          exact List.all_eq_true.mp reliefstampbinding32280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32360 : a<32360
          ·
            exact List.all_eq_true.mp reliefstampbinding32320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding32360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32520 : a<32520
      ·
        by_cases s32440 : a<32440
        ·
          exact List.all_eq_true.mp reliefstampbinding32400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32480 : a<32480
          ·
            exact List.all_eq_true.mp reliefstampbinding32440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding32480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32560 : a<32560
        ·
          exact List.all_eq_true.mp reliefstampbinding32520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32600 : a<32600
          ·
            exact List.all_eq_true.mp reliefstampbinding32560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding32600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
