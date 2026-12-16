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
private theorem partners32424_12714 : (List.range' 12714 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12719 : (List.range' 12719 6).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12725 : (List.range' 12725 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12730 : (List.range' 12730 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12735 : (List.range' 12735 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12740 : (List.range' 12740 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12745 : (List.range' 12745 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12750 : (List.range' 12750 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12755 : (List.range' 12755 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12760 : (List.range' 12760 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12765 : (List.range' 12765 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12770 : (List.range' 12770 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12775 : (List.range' 12775 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12780 : (List.range' 12780 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12785 : (List.range' 12785 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12790 : (List.range' 12790 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12795 : (List.range' 12795 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12800 : (List.range' 12800 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12805 : (List.range' 12805 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12810 : (List.range' 12810 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12815 : (List.range' 12815 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12820 : (List.range' 12820 5).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32424_12825 : (List.range' 12825 2).all (neighborCheck 32424)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32424 : (List.range' 32424 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32424 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 11 15
        (checked_append 12714 5 6 partners32424_12714 partners32424_12719)
        (checked_append 12725 5 10
          partners32424_12725
          (checked_append 12730 5 5 partners32424_12730 partners32424_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32424_12740
          (checked_append 12745 5 5 partners32424_12745 partners32424_12750))
        (checked_append 12755 5 10
          partners32424_12755
          (checked_append 12760 5 5 partners32424_12760 partners32424_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32424_12770
          (checked_append 12775 5 5 partners32424_12775 partners32424_12780))
        (checked_append 12785 5 10
          partners32424_12785
          (checked_append 12790 5 5 partners32424_12790 partners32424_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32424_12800
          (checked_append 12805 5 5 partners32424_12805 partners32424_12810))
        (checked_append 12815 5 7
          partners32424_12815
          (checked_append 12820 5 2 partners32424_12820 partners32424_12825))))))

theorem coverRun32424 : (List.range' 32424 1).all checkCoverage=true :=
  cornerCoverage32424
set_option maxRecDepth 20000 in
theorem coverRun32425 : (List.range' 32425 2).all checkCoverage=true := indexed_coverage_range 32425 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32427_12714 : (List.range' 12714 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12719 : (List.range' 12719 6).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12725 : (List.range' 12725 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12730 : (List.range' 12730 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12735 : (List.range' 12735 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12740 : (List.range' 12740 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12745 : (List.range' 12745 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12750 : (List.range' 12750 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12755 : (List.range' 12755 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12760 : (List.range' 12760 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12765 : (List.range' 12765 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12770 : (List.range' 12770 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12775 : (List.range' 12775 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12780 : (List.range' 12780 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12785 : (List.range' 12785 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12790 : (List.range' 12790 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12795 : (List.range' 12795 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12800 : (List.range' 12800 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12805 : (List.range' 12805 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12810 : (List.range' 12810 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12815 : (List.range' 12815 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12820 : (List.range' 12820 5).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32427_12825 : (List.range' 12825 2).all (neighborCheck 32427)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32427 : (List.range' 32427 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32427 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 11 15
        (checked_append 12714 5 6 partners32427_12714 partners32427_12719)
        (checked_append 12725 5 10
          partners32427_12725
          (checked_append 12730 5 5 partners32427_12730 partners32427_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32427_12740
          (checked_append 12745 5 5 partners32427_12745 partners32427_12750))
        (checked_append 12755 5 10
          partners32427_12755
          (checked_append 12760 5 5 partners32427_12760 partners32427_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32427_12770
          (checked_append 12775 5 5 partners32427_12775 partners32427_12780))
        (checked_append 12785 5 10
          partners32427_12785
          (checked_append 12790 5 5 partners32427_12790 partners32427_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32427_12800
          (checked_append 12805 5 5 partners32427_12805 partners32427_12810))
        (checked_append 12815 5 7
          partners32427_12815
          (checked_append 12820 5 2 partners32427_12820 partners32427_12825))))))

theorem coverRun32427 : (List.range' 32427 1).all checkCoverage=true :=
  cornerCoverage32427
set_option maxRecDepth 20000 in
private theorem partners32428_11637 : (List.range' 11637 6).all (neighborCheck 32428)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32428_11643 : (List.range' 11643 5).all (neighborCheck 32428)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32428_11648 : (List.range' 11648 5).all (neighborCheck 32428)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32428_11653 : (List.range' 11653 2).all (neighborCheck 32428)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32428 : (List.range' 32428 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32428 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 6 5 partners32428_11637 partners32428_11643)
    (checked_append 11648 5 2 partners32428_11648 partners32428_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32429 : (List.range' 32429 1).all checkCoverage=true := indexed_coverage_range 32429 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32428 : (List.range' 32428 2).all checkCoverage=true :=
  (checked_append 32428 1 1 cornerCoverage32428 cornerBlock32429)
theorem coverageStar60_4 (a : Nat) (lo : 32424≤a) (hi : a<32430) : checkCoverage a=true := by
  by_cases s32427 : a<32427
  ·
    by_cases s32425 : a<32425
    ·
      exact List.all_eq_true.mp coverRun32424 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32425 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32428 : a<32428
    ·
      exact List.all_eq_true.mp coverRun32427 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32428 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
