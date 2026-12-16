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
theorem reliefvertexindex540 : (List.range' 540 20).all quickIndex=true := indexed_corner_range 540 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex560 : (List.range' 560 20).all quickIndex=true := indexed_corner_range 560 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex580 : (List.range' 580 20).all quickIndex=true := indexed_corner_range 580 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex600 : (List.range' 600 20).all quickIndex=true := indexed_corner_range 600 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex620 : (List.range' 620 20).all quickIndex=true := indexed_corner_range 620 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex640 : (List.range' 640 20).all quickIndex=true := indexed_corner_range 640 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex660 : (List.range' 660 20).all quickIndex=true := indexed_corner_range 660 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex680 : (List.range' 680 20).all quickIndex=true := indexed_corner_range 680 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex700 : (List.range' 700 20).all quickIndex=true := indexed_corner_range 700 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex720 : (List.range' 720 20).all quickIndex=true := indexed_corner_range 720 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex740 : (List.range' 740 20).all quickIndex=true := indexed_corner_range 740 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex760 : (List.range' 760 20).all quickIndex=true := indexed_corner_range 760 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex780 : (List.range' 780 20).all quickIndex=true := indexed_corner_range 780 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex800 : (List.range' 800 20).all quickIndex=true := indexed_corner_range 800 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex820 : (List.range' 820 20).all quickIndex=true := indexed_corner_range 820 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex840 : (List.range' 840 20).all quickIndex=true := indexed_corner_range 840 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex860 : (List.range' 860 20).all quickIndex=true := indexed_corner_range 860 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex880 : (List.range' 880 20).all quickIndex=true := indexed_corner_range 880 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex900 : (List.range' 900 20).all quickIndex=true := indexed_corner_range 900 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex920 : (List.range' 920 20).all quickIndex=true := indexed_corner_range 920 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex940 : (List.range' 940 20).all quickIndex=true := indexed_corner_range 940 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex960 : (List.range' 960 20).all quickIndex=true := indexed_corner_range 960 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex980 : (List.range' 980 20).all quickIndex=true := indexed_corner_range 980 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex1000 : (List.range' 1000 20).all quickIndex=true := indexed_corner_range 1000 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex1020 : (List.range' 1020 20).all quickIndex=true := indexed_corner_range 1020 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex1040 : (List.range' 1040 20).all quickIndex=true := indexed_corner_range 1040 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefvertexindex1060 : (List.range' 1060 20).all quickIndex=true := indexed_corner_range 1060 20 (by rw [← Lookup.quickIndexF_indexed]; decide +kernel)
theorem checkRegionReliefVertexIndex1 (a : Nat) (lo : 540≤a) (hi : a<1080) : quickIndex a=true := by
  by_cases s800 : a<800
  ·
    by_cases s660 : a<660
    ·
      by_cases s600 : a<600
      ·
        by_cases s560 : a<560
        ·
          exact List.all_eq_true.mp reliefvertexindex540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s580 : a<580
          ·
            exact List.all_eq_true.mp reliefvertexindex560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s620 : a<620
        ·
          exact List.all_eq_true.mp reliefvertexindex600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s640 : a<640
          ·
            exact List.all_eq_true.mp reliefvertexindex620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s720 : a<720
      ·
        by_cases s680 : a<680
        ·
          exact List.all_eq_true.mp reliefvertexindex660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s700 : a<700
          ·
            exact List.all_eq_true.mp reliefvertexindex680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s760 : a<760
        ·
          by_cases s740 : a<740
          ·
            exact List.all_eq_true.mp reliefvertexindex720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s780 : a<780
          ·
            exact List.all_eq_true.mp reliefvertexindex760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s940 : a<940
    ·
      by_cases s860 : a<860
      ·
        by_cases s820 : a<820
        ·
          exact List.all_eq_true.mp reliefvertexindex800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s840 : a<840
          ·
            exact List.all_eq_true.mp reliefvertexindex820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s900 : a<900
        ·
          by_cases s880 : a<880
          ·
            exact List.all_eq_true.mp reliefvertexindex860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s920 : a<920
          ·
            exact List.all_eq_true.mp reliefvertexindex900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1000 : a<1000
      ·
        by_cases s960 : a<960
        ·
          exact List.all_eq_true.mp reliefvertexindex940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s980 : a<980
          ·
            exact List.all_eq_true.mp reliefvertexindex960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1040 : a<1040
        ·
          by_cases s1020 : a<1020
          ·
            exact List.all_eq_true.mp reliefvertexindex1000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex1020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1060 : a<1060
          ·
            exact List.all_eq_true.mp reliefvertexindex1040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex1060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
