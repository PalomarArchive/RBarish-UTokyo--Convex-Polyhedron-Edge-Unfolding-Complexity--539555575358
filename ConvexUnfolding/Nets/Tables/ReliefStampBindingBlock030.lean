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
theorem reliefstampbinding28800 : (List.range' 28800 40).all stampTest=true := indexed_stamp_range 28800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28840 : (List.range' 28840 40).all stampTest=true := indexed_stamp_range 28840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28880 : (List.range' 28880 40).all stampTest=true := indexed_stamp_range 28880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28920 : (List.range' 28920 40).all stampTest=true := indexed_stamp_range 28920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding28960 : (List.range' 28960 40).all stampTest=true := indexed_stamp_range 28960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29000 : (List.range' 29000 40).all stampTest=true := indexed_stamp_range 29000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29040 : (List.range' 29040 40).all stampTest=true := indexed_stamp_range 29040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29080 : (List.range' 29080 40).all stampTest=true := indexed_stamp_range 29080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29120 : (List.range' 29120 40).all stampTest=true := indexed_stamp_range 29120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29160 : (List.range' 29160 40).all stampTest=true := indexed_stamp_range 29160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29200 : (List.range' 29200 40).all stampTest=true := indexed_stamp_range 29200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29240 : (List.range' 29240 40).all stampTest=true := indexed_stamp_range 29240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29280 : (List.range' 29280 40).all stampTest=true := indexed_stamp_range 29280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29320 : (List.range' 29320 40).all stampTest=true := indexed_stamp_range 29320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29360 : (List.range' 29360 40).all stampTest=true := indexed_stamp_range 29360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29400 : (List.range' 29400 40).all stampTest=true := indexed_stamp_range 29400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29440 : (List.range' 29440 40).all stampTest=true := indexed_stamp_range 29440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29480 : (List.range' 29480 40).all stampTest=true := indexed_stamp_range 29480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29520 : (List.range' 29520 40).all stampTest=true := indexed_stamp_range 29520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29560 : (List.range' 29560 40).all stampTest=true := indexed_stamp_range 29560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29600 : (List.range' 29600 40).all stampTest=true := indexed_stamp_range 29600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29640 : (List.range' 29640 40).all stampTest=true := indexed_stamp_range 29640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29680 : (List.range' 29680 40).all stampTest=true := indexed_stamp_range 29680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29720 : (List.range' 29720 40).all stampTest=true := indexed_stamp_range 29720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding30 (a : Nat) (lo : 28800≤a) (hi : a<29760) : stampTest a=true := by
  by_cases s29280 : a<29280
  ·
    by_cases s29040 : a<29040
    ·
      by_cases s28920 : a<28920
      ·
        by_cases s28840 : a<28840
        ·
          exact List.all_eq_true.mp reliefstampbinding28800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28880 : a<28880
          ·
            exact List.all_eq_true.mp reliefstampbinding28840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding28880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28960 : a<28960
        ·
          exact List.all_eq_true.mp reliefstampbinding28920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29000 : a<29000
          ·
            exact List.all_eq_true.mp reliefstampbinding28960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding29000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s29160 : a<29160
      ·
        by_cases s29080 : a<29080
        ·
          exact List.all_eq_true.mp reliefstampbinding29040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29120 : a<29120
          ·
            exact List.all_eq_true.mp reliefstampbinding29080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding29120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29200 : a<29200
        ·
          exact List.all_eq_true.mp reliefstampbinding29160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29240 : a<29240
          ·
            exact List.all_eq_true.mp reliefstampbinding29200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding29240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s29520 : a<29520
    ·
      by_cases s29400 : a<29400
      ·
        by_cases s29320 : a<29320
        ·
          exact List.all_eq_true.mp reliefstampbinding29280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29360 : a<29360
          ·
            exact List.all_eq_true.mp reliefstampbinding29320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding29360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29440 : a<29440
        ·
          exact List.all_eq_true.mp reliefstampbinding29400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29480 : a<29480
          ·
            exact List.all_eq_true.mp reliefstampbinding29440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding29480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s29640 : a<29640
      ·
        by_cases s29560 : a<29560
        ·
          exact List.all_eq_true.mp reliefstampbinding29520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29600 : a<29600
          ·
            exact List.all_eq_true.mp reliefstampbinding29560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding29600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29680 : a<29680
        ·
          exact List.all_eq_true.mp reliefstampbinding29640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29720 : a<29720
          ·
            exact List.all_eq_true.mp reliefstampbinding29680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding29720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
