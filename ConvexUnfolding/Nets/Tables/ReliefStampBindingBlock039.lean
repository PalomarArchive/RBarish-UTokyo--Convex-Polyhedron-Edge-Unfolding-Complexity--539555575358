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
theorem reliefstampbinding37440 : (List.range' 37440 40).all stampTest=true := indexed_stamp_range 37440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37480 : (List.range' 37480 40).all stampTest=true := indexed_stamp_range 37480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37520 : (List.range' 37520 40).all stampTest=true := indexed_stamp_range 37520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37560 : (List.range' 37560 40).all stampTest=true := indexed_stamp_range 37560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37600 : (List.range' 37600 40).all stampTest=true := indexed_stamp_range 37600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37640 : (List.range' 37640 40).all stampTest=true := indexed_stamp_range 37640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37680 : (List.range' 37680 40).all stampTest=true := indexed_stamp_range 37680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding37720 : (List.range' 37720 17).all stampTest=true := indexed_stamp_range 37720 17 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding39 (a : Nat) (lo : 37440≤a) (hi : a<37737) : stampTest a=true := by
  by_cases s37600 : a<37600
  ·
    by_cases s37520 : a<37520
    ·
      by_cases s37480 : a<37480
      ·
        exact List.all_eq_true.mp reliefstampbinding37440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefstampbinding37480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s37560 : a<37560
      ·
        exact List.all_eq_true.mp reliefstampbinding37520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefstampbinding37560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s37680 : a<37680
    ·
      by_cases s37640 : a<37640
      ·
        exact List.all_eq_true.mp reliefstampbinding37600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefstampbinding37640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s37720 : a<37720
      ·
        exact List.all_eq_true.mp reliefstampbinding37680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefstampbinding37720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
