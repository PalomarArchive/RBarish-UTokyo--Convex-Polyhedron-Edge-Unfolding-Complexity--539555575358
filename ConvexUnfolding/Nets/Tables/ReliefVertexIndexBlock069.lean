module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickIndex
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefvertexindex37260 : (List.range' 37260 20).all quickIndex=true := indexed_corner_range 37260 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37280 : (List.range' 37280 20).all quickIndex=true := indexed_corner_range 37280 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37300 : (List.range' 37300 20).all quickIndex=true := indexed_corner_range 37300 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37320 : (List.range' 37320 20).all quickIndex=true := indexed_corner_range 37320 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37340 : (List.range' 37340 20).all quickIndex=true := indexed_corner_range 37340 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37360 : (List.range' 37360 20).all quickIndex=true := indexed_corner_range 37360 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37380 : (List.range' 37380 20).all quickIndex=true := indexed_corner_range 37380 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37400 : (List.range' 37400 20).all quickIndex=true := indexed_corner_range 37400 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37420 : (List.range' 37420 20).all quickIndex=true := indexed_corner_range 37420 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37440 : (List.range' 37440 20).all quickIndex=true := indexed_corner_range 37440 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37460 : (List.range' 37460 20).all quickIndex=true := indexed_corner_range 37460 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37480 : (List.range' 37480 20).all quickIndex=true := indexed_corner_range 37480 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37500 : (List.range' 37500 20).all quickIndex=true := indexed_corner_range 37500 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37520 : (List.range' 37520 20).all quickIndex=true := indexed_corner_range 37520 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37540 : (List.range' 37540 20).all quickIndex=true := indexed_corner_range 37540 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37560 : (List.range' 37560 20).all quickIndex=true := indexed_corner_range 37560 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37580 : (List.range' 37580 20).all quickIndex=true := indexed_corner_range 37580 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37600 : (List.range' 37600 20).all quickIndex=true := indexed_corner_range 37600 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37620 : (List.range' 37620 20).all quickIndex=true := indexed_corner_range 37620 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37640 : (List.range' 37640 20).all quickIndex=true := indexed_corner_range 37640 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37660 : (List.range' 37660 20).all quickIndex=true := indexed_corner_range 37660 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37680 : (List.range' 37680 20).all quickIndex=true := indexed_corner_range 37680 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37700 : (List.range' 37700 20).all quickIndex=true := indexed_corner_range 37700 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex37720 : (List.range' 37720 17).all quickIndex=true := indexed_corner_range 37720 17 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
theorem checkRegionReliefVertexIndex69 (a : Nat) (lo : 37260≤a) (hi : a<37737) : quickIndex a=true := by
  by_cases s37500 : a<37500
  ·
    by_cases s37380 : a<37380
    ·
      by_cases s37320 : a<37320
      ·
        by_cases s37280 : a<37280
        ·
          exact List.all_eq_true.mp reliefvertexindex37260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37300 : a<37300
          ·
            exact List.all_eq_true.mp reliefvertexindex37280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex37300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37340 : a<37340
        ·
          exact List.all_eq_true.mp reliefvertexindex37320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37360 : a<37360
          ·
            exact List.all_eq_true.mp reliefvertexindex37340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex37360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s37440 : a<37440
      ·
        by_cases s37400 : a<37400
        ·
          exact List.all_eq_true.mp reliefvertexindex37380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37420 : a<37420
          ·
            exact List.all_eq_true.mp reliefvertexindex37400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex37420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37460 : a<37460
        ·
          exact List.all_eq_true.mp reliefvertexindex37440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37480 : a<37480
          ·
            exact List.all_eq_true.mp reliefvertexindex37460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex37480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s37620 : a<37620
    ·
      by_cases s37560 : a<37560
      ·
        by_cases s37520 : a<37520
        ·
          exact List.all_eq_true.mp reliefvertexindex37500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37540 : a<37540
          ·
            exact List.all_eq_true.mp reliefvertexindex37520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex37540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37580 : a<37580
        ·
          exact List.all_eq_true.mp reliefvertexindex37560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37600 : a<37600
          ·
            exact List.all_eq_true.mp reliefvertexindex37580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex37600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s37680 : a<37680
      ·
        by_cases s37640 : a<37640
        ·
          exact List.all_eq_true.mp reliefvertexindex37620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37660 : a<37660
          ·
            exact List.all_eq_true.mp reliefvertexindex37640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex37660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37700 : a<37700
        ·
          exact List.all_eq_true.mp reliefvertexindex37680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37720 : a<37720
          ·
            exact List.all_eq_true.mp reliefvertexindex37700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex37720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
