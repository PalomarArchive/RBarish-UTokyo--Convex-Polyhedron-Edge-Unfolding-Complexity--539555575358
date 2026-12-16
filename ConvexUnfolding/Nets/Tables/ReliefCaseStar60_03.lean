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
private theorem partners32418_12714 : (List.range' 12714 6).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12720 : (List.range' 12720 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12725 : (List.range' 12725 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12730 : (List.range' 12730 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12735 : (List.range' 12735 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12740 : (List.range' 12740 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12745 : (List.range' 12745 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12750 : (List.range' 12750 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12755 : (List.range' 12755 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12760 : (List.range' 12760 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12765 : (List.range' 12765 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12770 : (List.range' 12770 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12775 : (List.range' 12775 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12780 : (List.range' 12780 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12785 : (List.range' 12785 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12790 : (List.range' 12790 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12795 : (List.range' 12795 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12800 : (List.range' 12800 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12805 : (List.range' 12805 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12810 : (List.range' 12810 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12815 : (List.range' 12815 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12820 : (List.range' 12820 5).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32418_12825 : (List.range' 12825 2).all (neighborCheck 32418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32418 : (List.range' 32418 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32418 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 11 15
        (checked_append 12714 6 5 partners32418_12714 partners32418_12720)
        (checked_append 12725 5 10
          partners32418_12725
          (checked_append 12730 5 5 partners32418_12730 partners32418_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32418_12740
          (checked_append 12745 5 5 partners32418_12745 partners32418_12750))
        (checked_append 12755 5 10
          partners32418_12755
          (checked_append 12760 5 5 partners32418_12760 partners32418_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32418_12770
          (checked_append 12775 5 5 partners32418_12775 partners32418_12780))
        (checked_append 12785 5 10
          partners32418_12785
          (checked_append 12790 5 5 partners32418_12790 partners32418_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32418_12800
          (checked_append 12805 5 5 partners32418_12805 partners32418_12810))
        (checked_append 12815 5 7
          partners32418_12815
          (checked_append 12820 5 2 partners32418_12820 partners32418_12825))))))

theorem coverRun32418 : (List.range' 32418 1).all checkCoverage=true :=
  cornerCoverage32418
set_option maxRecDepth 20000 in
private theorem partners32419_11255 : (List.range' 11255 6).all (neighborCheck 32419)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32419_11261 : (List.range' 11261 5).all (neighborCheck 32419)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32419_11266 : (List.range' 11266 2).all (neighborCheck 32419)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32419 : (List.range' 32419 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32419 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 6 7
    partners32419_11255
    (checked_append 11261 5 2 partners32419_11261 partners32419_11266)))

theorem coverRun32419 : (List.range' 32419 1).all checkCoverage=true :=
  cornerCoverage32419
set_option maxRecDepth 20000 in
private theorem partners32420_11637 : (List.range' 11637 6).all (neighborCheck 32420)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32420_11643 : (List.range' 11643 5).all (neighborCheck 32420)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32420_11648 : (List.range' 11648 5).all (neighborCheck 32420)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32420_11653 : (List.range' 11653 2).all (neighborCheck 32420)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32420 : (List.range' 32420 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32420 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 6 5 partners32420_11637 partners32420_11643)
    (checked_append 11648 5 2 partners32420_11648 partners32420_11653)))

theorem coverRun32420 : (List.range' 32420 1).all checkCoverage=true :=
  cornerCoverage32420
set_option maxRecDepth 20000 in
private theorem partners32421_12714 : (List.range' 12714 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12719 : (List.range' 12719 6).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12725 : (List.range' 12725 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12730 : (List.range' 12730 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12735 : (List.range' 12735 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12740 : (List.range' 12740 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12745 : (List.range' 12745 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12750 : (List.range' 12750 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12755 : (List.range' 12755 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12760 : (List.range' 12760 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12765 : (List.range' 12765 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12770 : (List.range' 12770 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12775 : (List.range' 12775 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12780 : (List.range' 12780 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12785 : (List.range' 12785 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12790 : (List.range' 12790 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12795 : (List.range' 12795 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12800 : (List.range' 12800 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12805 : (List.range' 12805 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12810 : (List.range' 12810 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12815 : (List.range' 12815 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12820 : (List.range' 12820 5).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32421_12825 : (List.range' 12825 2).all (neighborCheck 32421)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32421 : (List.range' 32421 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32421 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 11 15
        (checked_append 12714 5 6 partners32421_12714 partners32421_12719)
        (checked_append 12725 5 10
          partners32421_12725
          (checked_append 12730 5 5 partners32421_12730 partners32421_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32421_12740
          (checked_append 12745 5 5 partners32421_12745 partners32421_12750))
        (checked_append 12755 5 10
          partners32421_12755
          (checked_append 12760 5 5 partners32421_12760 partners32421_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32421_12770
          (checked_append 12775 5 5 partners32421_12775 partners32421_12780))
        (checked_append 12785 5 10
          partners32421_12785
          (checked_append 12790 5 5 partners32421_12790 partners32421_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32421_12800
          (checked_append 12805 5 5 partners32421_12805 partners32421_12810))
        (checked_append 12815 5 7
          partners32421_12815
          (checked_append 12820 5 2 partners32421_12820 partners32421_12825))))))

theorem coverRun32421 : (List.range' 32421 1).all checkCoverage=true :=
  cornerCoverage32421
set_option maxRecDepth 20000 in
private theorem cornerBlock32422 : (List.range' 32422 1).all checkCoverage=true := indexed_coverage_range 32422 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32423_11255 : (List.range' 11255 6).all (neighborCheck 32423)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32423_11261 : (List.range' 11261 5).all (neighborCheck 32423)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32423_11266 : (List.range' 11266 2).all (neighborCheck 32423)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32423 : (List.range' 32423 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32423 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 6 7
    partners32423_11255
    (checked_append 11261 5 2 partners32423_11261 partners32423_11266)))

theorem coverRun32422 : (List.range' 32422 2).all checkCoverage=true :=
  (checked_append 32422 1 1 cornerBlock32422 cornerCoverage32423)
theorem coverageStar60_3 (a : Nat) (lo : 32418≤a) (hi : a<32424) : checkCoverage a=true := by
  by_cases s32420 : a<32420
  ·
    by_cases s32419 : a<32419
    ·
      exact List.all_eq_true.mp coverRun32418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32419 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32421 : a<32421
    ·
      exact List.all_eq_true.mp coverRun32420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32422 : a<32422
      ·
        exact List.all_eq_true.mp coverRun32421 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
