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
private theorem partners32436_12714 : (List.range' 12714 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12719 : (List.range' 12719 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12724 : (List.range' 12724 6).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12730 : (List.range' 12730 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12735 : (List.range' 12735 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12740 : (List.range' 12740 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12745 : (List.range' 12745 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12750 : (List.range' 12750 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12755 : (List.range' 12755 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12760 : (List.range' 12760 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12765 : (List.range' 12765 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12770 : (List.range' 12770 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12775 : (List.range' 12775 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12780 : (List.range' 12780 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12785 : (List.range' 12785 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12790 : (List.range' 12790 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12795 : (List.range' 12795 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12800 : (List.range' 12800 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12805 : (List.range' 12805 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12810 : (List.range' 12810 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12815 : (List.range' 12815 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12820 : (List.range' 12820 5).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32436_12825 : (List.range' 12825 2).all (neighborCheck 32436)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32436 : (List.range' 32436 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32436 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32436_12714 partners32436_12719)
        (checked_append 12724 6 10
          partners32436_12724
          (checked_append 12730 5 5 partners32436_12730 partners32436_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32436_12740
          (checked_append 12745 5 5 partners32436_12745 partners32436_12750))
        (checked_append 12755 5 10
          partners32436_12755
          (checked_append 12760 5 5 partners32436_12760 partners32436_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32436_12770
          (checked_append 12775 5 5 partners32436_12775 partners32436_12780))
        (checked_append 12785 5 10
          partners32436_12785
          (checked_append 12790 5 5 partners32436_12790 partners32436_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32436_12800
          (checked_append 12805 5 5 partners32436_12805 partners32436_12810))
        (checked_append 12815 5 7
          partners32436_12815
          (checked_append 12820 5 2 partners32436_12820 partners32436_12825))))))

theorem coverRun32436 : (List.range' 32436 1).all checkCoverage=true :=
  cornerCoverage32436
set_option maxRecDepth 20000 in
theorem coverRun32437 : (List.range' 32437 2).all checkCoverage=true := indexed_coverage_range 32437 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32439_12714 : (List.range' 12714 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12719 : (List.range' 12719 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12724 : (List.range' 12724 6).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12730 : (List.range' 12730 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12735 : (List.range' 12735 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12740 : (List.range' 12740 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12745 : (List.range' 12745 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12750 : (List.range' 12750 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12755 : (List.range' 12755 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12760 : (List.range' 12760 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12765 : (List.range' 12765 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12770 : (List.range' 12770 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12775 : (List.range' 12775 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12780 : (List.range' 12780 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12785 : (List.range' 12785 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12790 : (List.range' 12790 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12795 : (List.range' 12795 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12800 : (List.range' 12800 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12805 : (List.range' 12805 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12810 : (List.range' 12810 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12815 : (List.range' 12815 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12820 : (List.range' 12820 5).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32439_12825 : (List.range' 12825 2).all (neighborCheck 32439)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32439 : (List.range' 32439 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32439 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32439_12714 partners32439_12719)
        (checked_append 12724 6 10
          partners32439_12724
          (checked_append 12730 5 5 partners32439_12730 partners32439_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32439_12740
          (checked_append 12745 5 5 partners32439_12745 partners32439_12750))
        (checked_append 12755 5 10
          partners32439_12755
          (checked_append 12760 5 5 partners32439_12760 partners32439_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32439_12770
          (checked_append 12775 5 5 partners32439_12775 partners32439_12780))
        (checked_append 12785 5 10
          partners32439_12785
          (checked_append 12790 5 5 partners32439_12790 partners32439_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32439_12800
          (checked_append 12805 5 5 partners32439_12805 partners32439_12810))
        (checked_append 12815 5 7
          partners32439_12815
          (checked_append 12820 5 2 partners32439_12820 partners32439_12825))))))

theorem coverRun32439 : (List.range' 32439 1).all checkCoverage=true :=
  cornerCoverage32439
set_option maxRecDepth 20000 in
theorem coverRun32440 : (List.range' 32440 2).all checkCoverage=true := indexed_coverage_range 32440 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_6 (a : Nat) (lo : 32436≤a) (hi : a<32442) : checkCoverage a=true := by
  by_cases s32439 : a<32439
  ·
    by_cases s32437 : a<32437
    ·
      exact List.all_eq_true.mp coverRun32436 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32437 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32440 : a<32440
    ·
      exact List.all_eq_true.mp coverRun32439 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
