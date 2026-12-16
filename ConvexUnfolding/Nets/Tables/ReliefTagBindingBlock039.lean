module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding29250 : (List.range' 29250 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29274 : (List.range' 29274 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29298 : (List.range' 29298 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29322 : (List.range' 29322 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29346 : (List.range' 29346 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29370 : (List.range' 29370 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29394 : (List.range' 29394 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29418 : (List.range' 29418 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29442 : (List.range' 29442 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29466 : (List.range' 29466 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29490 : (List.range' 29490 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29514 : (List.range' 29514 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29538 : (List.range' 29538 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29562 : (List.range' 29562 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29586 : (List.range' 29586 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29610 : (List.range' 29610 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29634 : (List.range' 29634 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29658 : (List.range' 29658 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29682 : (List.range' 29682 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29706 : (List.range' 29706 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29730 : (List.range' 29730 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29754 : (List.range' 29754 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29778 : (List.range' 29778 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29802 : (List.range' 29802 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29826 : (List.range' 29826 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29850 : (List.range' 29850 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29874 : (List.range' 29874 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29898 : (List.range' 29898 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29922 : (List.range' 29922 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29946 : (List.range' 29946 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29970 : (List.range' 29970 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding29994 : (List.range' 29994 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding39 (a : Nat) (lo : 29250≤a) (hi : a<30000) : quickTagTest a=true := by
  by_cases s29634 : a<29634
  ·
    by_cases s29442 : a<29442
    ·
      by_cases s29346 : a<29346
      ·
        by_cases s29298 : a<29298
        ·
          by_cases s29274 : a<29274
          ·
            exact List.all_eq_true.mp relieftagbinding29250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29322 : a<29322
          ·
            exact List.all_eq_true.mp relieftagbinding29298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29394 : a<29394
        ·
          by_cases s29370 : a<29370
          ·
            exact List.all_eq_true.mp relieftagbinding29346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29418 : a<29418
          ·
            exact List.all_eq_true.mp relieftagbinding29394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s29538 : a<29538
      ·
        by_cases s29490 : a<29490
        ·
          by_cases s29466 : a<29466
          ·
            exact List.all_eq_true.mp relieftagbinding29442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29514 : a<29514
          ·
            exact List.all_eq_true.mp relieftagbinding29490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29586 : a<29586
        ·
          by_cases s29562 : a<29562
          ·
            exact List.all_eq_true.mp relieftagbinding29538 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29562 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29610 : a<29610
          ·
            exact List.all_eq_true.mp relieftagbinding29586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s29826 : a<29826
    ·
      by_cases s29730 : a<29730
      ·
        by_cases s29682 : a<29682
        ·
          by_cases s29658 : a<29658
          ·
            exact List.all_eq_true.mp relieftagbinding29634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29706 : a<29706
          ·
            exact List.all_eq_true.mp relieftagbinding29682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29778 : a<29778
        ·
          by_cases s29754 : a<29754
          ·
            exact List.all_eq_true.mp relieftagbinding29730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29754 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29802 : a<29802
          ·
            exact List.all_eq_true.mp relieftagbinding29778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s29922 : a<29922
      ·
        by_cases s29874 : a<29874
        ·
          by_cases s29850 : a<29850
          ·
            exact List.all_eq_true.mp relieftagbinding29826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29898 : a<29898
          ·
            exact List.all_eq_true.mp relieftagbinding29874 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29898 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29970 : a<29970
        ·
          by_cases s29946 : a<29946
          ·
            exact List.all_eq_true.mp relieftagbinding29922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29994 : a<29994
          ·
            exact List.all_eq_true.mp relieftagbinding29970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding29994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
