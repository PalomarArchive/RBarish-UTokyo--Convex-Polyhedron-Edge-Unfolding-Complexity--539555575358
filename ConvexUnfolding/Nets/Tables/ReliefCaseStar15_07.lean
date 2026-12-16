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
private theorem partners8415_12714 : (List.range' 12714 5).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12719 : (List.range' 12719 5).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12724 : (List.range' 12724 5).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12729 : (List.range' 12729 5).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12734 : (List.range' 12734 5).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12739 : (List.range' 12739 5).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12744 : (List.range' 12744 5).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12749 : (List.range' 12749 10).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12759 : (List.range' 12759 10).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12769 : (List.range' 12769 10).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12779 : (List.range' 12779 10).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12789 : (List.range' 12789 10).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12799 : (List.range' 12799 10).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12809 : (List.range' 12809 10).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8415_12819 : (List.range' 12819 8).all (neighborCheck 8415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8415 : (List.range' 8415 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8415 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8415_12714
        (checked_append 12719 5 5 partners8415_12719 partners8415_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8415_12729 partners8415_12734)
        (checked_append 12739 5 5 partners8415_12739 partners8415_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8415_12749 partners8415_12759)
        (checked_append 12769 10 10 partners8415_12769 partners8415_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8415_12789 partners8415_12799)
        (checked_append 12809 10 8 partners8415_12809 partners8415_12819)))))

theorem coverRun8415 : (List.range' 8415 1).all checkCoverage=true :=
  cornerCoverage8415
set_option maxRecDepth 20000 in
theorem coverRun8416 : (List.range' 8416 2).all checkCoverage=true := indexed_coverage_range 8416 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8418_12714 : (List.range' 12714 5).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12719 : (List.range' 12719 5).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12724 : (List.range' 12724 5).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12729 : (List.range' 12729 5).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12734 : (List.range' 12734 5).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12739 : (List.range' 12739 5).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12744 : (List.range' 12744 5).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12749 : (List.range' 12749 10).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12759 : (List.range' 12759 10).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12769 : (List.range' 12769 10).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12779 : (List.range' 12779 10).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12789 : (List.range' 12789 10).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12799 : (List.range' 12799 10).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12809 : (List.range' 12809 10).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8418_12819 : (List.range' 12819 8).all (neighborCheck 8418)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8418 : (List.range' 8418 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8418 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8418_12714
        (checked_append 12719 5 5 partners8418_12719 partners8418_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8418_12729 partners8418_12734)
        (checked_append 12739 5 5 partners8418_12739 partners8418_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8418_12749 partners8418_12759)
        (checked_append 12769 10 10 partners8418_12769 partners8418_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8418_12789 partners8418_12799)
        (checked_append 12809 10 8 partners8418_12809 partners8418_12819)))))

theorem coverRun8418 : (List.range' 8418 1).all checkCoverage=true :=
  cornerCoverage8418
set_option maxRecDepth 20000 in
theorem coverRun8419 : (List.range' 8419 16).all checkCoverage=true := indexed_coverage_range 8419 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8435 : (List.range' 8435 16).all checkCoverage=true := indexed_coverage_range 8435 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8451 : (List.range' 8451 16).all checkCoverage=true := indexed_coverage_range 8451 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8467 : (List.range' 8467 16).all checkCoverage=true := indexed_coverage_range 8467 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8483 : (List.range' 8483 16).all checkCoverage=true := indexed_coverage_range 8483 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8499 : (List.range' 8499 16).all checkCoverage=true := indexed_coverage_range 8499 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8515 : (List.range' 8515 16).all checkCoverage=true := indexed_coverage_range 8515 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8531 : (List.range' 8531 16).all checkCoverage=true := indexed_coverage_range 8531 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8547 : (List.range' 8547 16).all checkCoverage=true := indexed_coverage_range 8547 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8563 : (List.range' 8563 16).all checkCoverage=true := indexed_coverage_range 8563 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8579 : (List.range' 8579 16).all checkCoverage=true := indexed_coverage_range 8579 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar15_7 (a : Nat) (lo : 8415≤a) (hi : a<8595) : checkCoverage a=true := by
  by_cases s8483 : a<8483
  ·
    by_cases s8419 : a<8419
    ·
      by_cases s8416 : a<8416
      ·
        exact List.all_eq_true.mp coverRun8415 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8418 : a<8418
        ·
          exact List.all_eq_true.mp coverRun8416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8451 : a<8451
      ·
        by_cases s8435 : a<8435
        ·
          exact List.all_eq_true.mp coverRun8419 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8435 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8467 : a<8467
        ·
          exact List.all_eq_true.mp coverRun8451 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8467 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8531 : a<8531
    ·
      by_cases s8499 : a<8499
      ·
        exact List.all_eq_true.mp coverRun8483 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8515 : a<8515
        ·
          exact List.all_eq_true.mp coverRun8499 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8515 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8563 : a<8563
      ·
        by_cases s8547 : a<8547
        ·
          exact List.all_eq_true.mp coverRun8531 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8547 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8579 : a<8579
        ·
          exact List.all_eq_true.mp coverRun8563 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8579 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
