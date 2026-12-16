module
public import ConvexUnfolding.Nets.Tables.ReliefLookupPair
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners
public import ConvexUnfolding.Nets.Tables.ReliefCoverageNeighbor
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
private theorem partners32844_12714 : (List.range' 12714 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12719 : (List.range' 12719 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12724 : (List.range' 12724 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12729 : (List.range' 12729 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12734 : (List.range' 12734 6).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12740 : (List.range' 12740 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12745 : (List.range' 12745 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12750 : (List.range' 12750 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12755 : (List.range' 12755 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12760 : (List.range' 12760 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12765 : (List.range' 12765 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12770 : (List.range' 12770 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12775 : (List.range' 12775 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12780 : (List.range' 12780 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12785 : (List.range' 12785 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12790 : (List.range' 12790 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12795 : (List.range' 12795 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12800 : (List.range' 12800 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12805 : (List.range' 12805 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12810 : (List.range' 12810 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12815 : (List.range' 12815 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12820 : (List.range' 12820 5).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32844_12825 : (List.range' 12825 2).all (neighborCheck 32844)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32844 : (List.range' 32844 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32844 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32844_12714 partners32844_12719)
        (checked_append 12724 5 11
          partners32844_12724
          (checked_append 12729 5 6 partners32844_12729 partners32844_12734)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32844_12740
          (checked_append 12745 5 5 partners32844_12745 partners32844_12750))
        (checked_append 12755 5 10
          partners32844_12755
          (checked_append 12760 5 5 partners32844_12760 partners32844_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32844_12770
          (checked_append 12775 5 5 partners32844_12775 partners32844_12780))
        (checked_append 12785 5 10
          partners32844_12785
          (checked_append 12790 5 5 partners32844_12790 partners32844_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32844_12800
          (checked_append 12805 5 5 partners32844_12805 partners32844_12810))
        (checked_append 12815 5 7
          partners32844_12815
          (checked_append 12820 5 2 partners32844_12820 partners32844_12825))))))

theorem coverRun32844 : (List.range' 32844 1).all checkCoverage=true :=
  cornerCoverage32844
set_option maxRecDepth 20000 in
private theorem cornerBlock32845 : (List.range' 32845 1).all checkCoverage=true := indexed_coverage_range 32845 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32846_14750 : (List.range' 14750 6).all (neighborCheck 32846)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32846_14756 : (List.range' 14756 5).all (neighborCheck 32846)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32846_14761 : (List.range' 14761 5).all (neighborCheck 32846)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32846_14766 : (List.range' 14766 5).all (neighborCheck 32846)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32846 : (List.range' 32846 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32846 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 6 5 partners32846_14750 partners32846_14756)
    (checked_append 14761 5 5 partners32846_14761 partners32846_14766)))

theorem coverRun32845 : (List.range' 32845 2).all checkCoverage=true :=
  (checked_append 32845 1 1 cornerBlock32845 cornerCoverage32846)
set_option maxRecDepth 20000 in
private theorem partners32847_12714 : (List.range' 12714 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12719 : (List.range' 12719 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12724 : (List.range' 12724 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12729 : (List.range' 12729 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12734 : (List.range' 12734 6).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12740 : (List.range' 12740 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12745 : (List.range' 12745 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12750 : (List.range' 12750 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12755 : (List.range' 12755 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12760 : (List.range' 12760 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12765 : (List.range' 12765 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12770 : (List.range' 12770 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12775 : (List.range' 12775 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12780 : (List.range' 12780 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12785 : (List.range' 12785 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12790 : (List.range' 12790 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12795 : (List.range' 12795 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12800 : (List.range' 12800 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12805 : (List.range' 12805 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12810 : (List.range' 12810 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12815 : (List.range' 12815 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12820 : (List.range' 12820 5).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32847_12825 : (List.range' 12825 2).all (neighborCheck 32847)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32847 : (List.range' 32847 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32847 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32847_12714 partners32847_12719)
        (checked_append 12724 5 11
          partners32847_12724
          (checked_append 12729 5 6 partners32847_12729 partners32847_12734)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32847_12740
          (checked_append 12745 5 5 partners32847_12745 partners32847_12750))
        (checked_append 12755 5 10
          partners32847_12755
          (checked_append 12760 5 5 partners32847_12760 partners32847_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32847_12770
          (checked_append 12775 5 5 partners32847_12775 partners32847_12780))
        (checked_append 12785 5 10
          partners32847_12785
          (checked_append 12790 5 5 partners32847_12790 partners32847_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32847_12800
          (checked_append 12805 5 5 partners32847_12805 partners32847_12810))
        (checked_append 12815 5 7
          partners32847_12815
          (checked_append 12820 5 2 partners32847_12820 partners32847_12825))))))

theorem coverRun32847 : (List.range' 32847 1).all checkCoverage=true :=
  cornerCoverage32847
set_option maxRecDepth 20000 in
theorem coverRun32848 : (List.range' 32848 2).all checkCoverage=true := indexed_coverage_range 32848 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_25 (a : Nat) (lo : 32844≤a) (hi : a<32850) : checkCoverage a=true := by
  by_cases s32847 : a<32847
  ·
    by_cases s32845 : a<32845
    ·
      exact List.all_eq_true.mp coverRun32844 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32845 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32848 : a<32848
    ·
      exact List.all_eq_true.mp coverRun32847 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32848 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
