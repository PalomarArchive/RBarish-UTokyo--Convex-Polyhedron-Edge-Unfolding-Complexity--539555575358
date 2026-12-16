module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding31500 : (List.range' 31500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31524 : (List.range' 31524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31548 : (List.range' 31548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31572 : (List.range' 31572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31596 : (List.range' 31596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31620 : (List.range' 31620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31644 : (List.range' 31644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31668 : (List.range' 31668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31692 : (List.range' 31692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31716 : (List.range' 31716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31740 : (List.range' 31740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31764 : (List.range' 31764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31788 : (List.range' 31788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31812 : (List.range' 31812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31836 : (List.range' 31836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31860 : (List.range' 31860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31884 : (List.range' 31884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31908 : (List.range' 31908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31932 : (List.range' 31932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31956 : (List.range' 31956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31980 : (List.range' 31980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding32004 : (List.range' 32004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding32028 : (List.range' 32028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding32052 : (List.range' 32052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding32076 : (List.range' 32076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding32100 : (List.range' 32100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding32124 : (List.range' 32124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding32148 : (List.range' 32148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding32172 : (List.range' 32172 2).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding42 (a : Nat) (lo : 31500≤a) (hi : a<32174) : quickTagTest a=true := by
  by_cases s31836 : a<31836
  ·
    by_cases s31668 : a<31668
    ·
      by_cases s31572 : a<31572
      ·
        by_cases s31524 : a<31524
        ·
          exact List.all_eq_true.mp relieftagbinding31500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31548 : a<31548
          ·
            exact List.all_eq_true.mp relieftagbinding31524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31620 : a<31620
        ·
          by_cases s31596 : a<31596
          ·
            exact List.all_eq_true.mp relieftagbinding31572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31644 : a<31644
          ·
            exact List.all_eq_true.mp relieftagbinding31620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31740 : a<31740
      ·
        by_cases s31692 : a<31692
        ·
          exact List.all_eq_true.mp relieftagbinding31668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31716 : a<31716
          ·
            exact List.all_eq_true.mp relieftagbinding31692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31788 : a<31788
        ·
          by_cases s31764 : a<31764
          ·
            exact List.all_eq_true.mp relieftagbinding31740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31812 : a<31812
          ·
            exact List.all_eq_true.mp relieftagbinding31788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32004 : a<32004
    ·
      by_cases s31908 : a<31908
      ·
        by_cases s31860 : a<31860
        ·
          exact List.all_eq_true.mp relieftagbinding31836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31884 : a<31884
          ·
            exact List.all_eq_true.mp relieftagbinding31860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31956 : a<31956
        ·
          by_cases s31932 : a<31932
          ·
            exact List.all_eq_true.mp relieftagbinding31908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31980 : a<31980
          ·
            exact List.all_eq_true.mp relieftagbinding31956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32100 : a<32100
      ·
        by_cases s32052 : a<32052
        ·
          by_cases s32028 : a<32028
          ·
            exact List.all_eq_true.mp relieftagbinding32004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding32028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32076 : a<32076
          ·
            exact List.all_eq_true.mp relieftagbinding32052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding32076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32148 : a<32148
        ·
          by_cases s32124 : a<32124
          ·
            exact List.all_eq_true.mp relieftagbinding32100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding32124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32172 : a<32172
          ·
            exact List.all_eq_true.mp relieftagbinding32148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding32172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
