module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding22500 : (List.range' 22500 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22524 : (List.range' 22524 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22548 : (List.range' 22548 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22572 : (List.range' 22572 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22596 : (List.range' 22596 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22620 : (List.range' 22620 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22644 : (List.range' 22644 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22668 : (List.range' 22668 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22692 : (List.range' 22692 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22716 : (List.range' 22716 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22740 : (List.range' 22740 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22764 : (List.range' 22764 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22788 : (List.range' 22788 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22812 : (List.range' 22812 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22836 : (List.range' 22836 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22860 : (List.range' 22860 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22884 : (List.range' 22884 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22908 : (List.range' 22908 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22932 : (List.range' 22932 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22956 : (List.range' 22956 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding22980 : (List.range' 22980 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23004 : (List.range' 23004 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23028 : (List.range' 23028 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23052 : (List.range' 23052 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23076 : (List.range' 23076 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23100 : (List.range' 23100 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23124 : (List.range' 23124 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23148 : (List.range' 23148 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23172 : (List.range' 23172 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23196 : (List.range' 23196 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23220 : (List.range' 23220 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding23244 : (List.range' 23244 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding30 (a : Nat) (lo : 22500≤a) (hi : a<23250) : quickTagTest a=true := by
  by_cases s22884 : a<22884
  ·
    by_cases s22692 : a<22692
    ·
      by_cases s22596 : a<22596
      ·
        by_cases s22548 : a<22548
        ·
          by_cases s22524 : a<22524
          ·
            exact List.all_eq_true.mp relieftagbinding22500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22572 : a<22572
          ·
            exact List.all_eq_true.mp relieftagbinding22548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22644 : a<22644
        ·
          by_cases s22620 : a<22620
          ·
            exact List.all_eq_true.mp relieftagbinding22596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22668 : a<22668
          ·
            exact List.all_eq_true.mp relieftagbinding22644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22668 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s22788 : a<22788
      ·
        by_cases s22740 : a<22740
        ·
          by_cases s22716 : a<22716
          ·
            exact List.all_eq_true.mp relieftagbinding22692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22764 : a<22764
          ·
            exact List.all_eq_true.mp relieftagbinding22740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22836 : a<22836
        ·
          by_cases s22812 : a<22812
          ·
            exact List.all_eq_true.mp relieftagbinding22788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22860 : a<22860
          ·
            exact List.all_eq_true.mp relieftagbinding22836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s23076 : a<23076
    ·
      by_cases s22980 : a<22980
      ·
        by_cases s22932 : a<22932
        ·
          by_cases s22908 : a<22908
          ·
            exact List.all_eq_true.mp relieftagbinding22884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22956 : a<22956
          ·
            exact List.all_eq_true.mp relieftagbinding22932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding22956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23028 : a<23028
        ·
          by_cases s23004 : a<23004
          ·
            exact List.all_eq_true.mp relieftagbinding22980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23052 : a<23052
          ·
            exact List.all_eq_true.mp relieftagbinding23028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23172 : a<23172
      ·
        by_cases s23124 : a<23124
        ·
          by_cases s23100 : a<23100
          ·
            exact List.all_eq_true.mp relieftagbinding23076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23148 : a<23148
          ·
            exact List.all_eq_true.mp relieftagbinding23124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23220 : a<23220
        ·
          by_cases s23196 : a<23196
          ·
            exact List.all_eq_true.mp relieftagbinding23172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23244 : a<23244
          ·
            exact List.all_eq_true.mp relieftagbinding23220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding23244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
