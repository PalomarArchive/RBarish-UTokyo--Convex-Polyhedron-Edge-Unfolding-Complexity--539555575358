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
private theorem partners33623_6467 : (List.range' 6467 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6472 : (List.range' 6472 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6477 : (List.range' 6477 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6482 : (List.range' 6482 6).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6488 : (List.range' 6488 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6493 : (List.range' 6493 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6498 : (List.range' 6498 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6503 : (List.range' 6503 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6508 : (List.range' 6508 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6513 : (List.range' 6513 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6518 : (List.range' 6518 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6523 : (List.range' 6523 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6528 : (List.range' 6528 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6533 : (List.range' 6533 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6538 : (List.range' 6538 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6543 : (List.range' 6543 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6548 : (List.range' 6548 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6553 : (List.range' 6553 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6558 : (List.range' 6558 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6563 : (List.range' 6563 5).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33623_6568 : (List.range' 6568 2).all (neighborCheck 33623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33623 : (List.range' 33623 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33623 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners33623_6467 partners33623_6472)
        (checked_append 6477 5 11
          partners33623_6477
          (checked_append 6482 6 5 partners33623_6482 partners33623_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners33623_6493 partners33623_6498)
        (checked_append 6503 5 10
          partners33623_6503
          (checked_append 6508 5 5 partners33623_6508 partners33623_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33623_6518 partners33623_6523)
        (checked_append 6528 5 10
          partners33623_6528
          (checked_append 6533 5 5 partners33623_6533 partners33623_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33623_6543
          (checked_append 6548 5 5 partners33623_6548 partners33623_6553))
        (checked_append 6558 5 7
          partners33623_6558
          (checked_append 6563 5 2 partners33623_6563 partners33623_6568))))))

theorem coverRun33623 : (List.range' 33623 1).all checkCoverage=true :=
  cornerCoverage33623
set_option maxRecDepth 20000 in
private theorem partners33624_9513 : (List.range' 9513 5).all (neighborCheck 33624)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33624_9518 : (List.range' 9518 5).all (neighborCheck 33624)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33624_9523 : (List.range' 9523 6).all (neighborCheck 33624)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33624_9529 : (List.range' 9529 3).all (neighborCheck 33624)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33624 : (List.range' 33624 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33624 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 10 9
    (checked_append 9513 5 5 partners33624_9513 partners33624_9518)
    (checked_append 9523 6 3 partners33624_9523 partners33624_9529)))

theorem coverRun33624 : (List.range' 33624 1).all checkCoverage=true :=
  cornerCoverage33624
set_option maxRecDepth 20000 in
private theorem partners33625_7652 : (List.range' 7652 6).all (neighborCheck 33625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33625_7658 : (List.range' 7658 5).all (neighborCheck 33625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33625_7663 : (List.range' 7663 1).all (neighborCheck 33625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33625 : (List.range' 33625 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33625 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 6 6
    partners33625_7652
    (checked_append 7658 5 1 partners33625_7658 partners33625_7663)))

set_option maxRecDepth 20000 in
private theorem partners33626_7692 : (List.range' 7692 6).all (neighborCheck 33626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33626_7698 : (List.range' 7698 5).all (neighborCheck 33626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33626_7703 : (List.range' 7703 5).all (neighborCheck 33626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33626 : (List.range' 33626 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33626 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 6 10
    partners33626_7692
    (checked_append 7698 5 5 partners33626_7698 partners33626_7703)))

theorem coverRun33625 : (List.range' 33625 2).all checkCoverage=true :=
  (checked_append 33625 1 1 cornerCoverage33625 cornerCoverage33626)
set_option maxRecDepth 20000 in
private theorem partners33627_9513 : (List.range' 9513 5).all (neighborCheck 33627)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33627_9518 : (List.range' 9518 5).all (neighborCheck 33627)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33627_9523 : (List.range' 9523 6).all (neighborCheck 33627)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33627_9529 : (List.range' 9529 3).all (neighborCheck 33627)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33627 : (List.range' 33627 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33627 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 10 9
    (checked_append 9513 5 5 partners33627_9513 partners33627_9518)
    (checked_append 9523 6 3 partners33627_9523 partners33627_9529)))

theorem coverRun33627 : (List.range' 33627 1).all checkCoverage=true :=
  cornerCoverage33627
set_option maxRecDepth 20000 in
private theorem partners33628_7829 : (List.range' 7829 6).all (neighborCheck 33628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33628_7835 : (List.range' 7835 5).all (neighborCheck 33628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33628_7840 : (List.range' 7840 5).all (neighborCheck 33628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33628_7845 : (List.range' 7845 2).all (neighborCheck 33628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33628 : (List.range' 33628 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33628 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 6 5 partners33628_7829 partners33628_7835)
    (checked_append 7840 5 2 partners33628_7840 partners33628_7845)))

theorem coverRun33628 : (List.range' 33628 1).all checkCoverage=true :=
  cornerCoverage33628
set_option maxRecDepth 20000 in
private theorem partners33629_7652 : (List.range' 7652 6).all (neighborCheck 33629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33629_7658 : (List.range' 7658 5).all (neighborCheck 33629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33629_7663 : (List.range' 7663 1).all (neighborCheck 33629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33629 : (List.range' 33629 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33629 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 6 6
    partners33629_7652
    (checked_append 7658 5 1 partners33629_7658 partners33629_7663)))

theorem coverRun33629 : (List.range' 33629 1).all checkCoverage=true :=
  cornerCoverage33629
set_option maxRecDepth 20000 in
private theorem partners33630_9513 : (List.range' 9513 5).all (neighborCheck 33630)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33630_9518 : (List.range' 9518 5).all (neighborCheck 33630)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33630_9523 : (List.range' 9523 6).all (neighborCheck 33630)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33630_9529 : (List.range' 9529 3).all (neighborCheck 33630)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33630 : (List.range' 33630 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33630 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 10 9
    (checked_append 9513 5 5 partners33630_9513 partners33630_9518)
    (checked_append 9523 6 3 partners33630_9523 partners33630_9529)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33631 : (List.range' 33631 1).all checkCoverage=true := indexed_coverage_range 33631 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33630 : (List.range' 33630 2).all checkCoverage=true :=
  (checked_append 33630 1 1 cornerCoverage33630 cornerBlock33631)
set_option maxRecDepth 20000 in
private theorem cornerBlock33632 : (List.range' 33632 1).all checkCoverage=true := indexed_coverage_range 33632 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33633_9513 : (List.range' 9513 5).all (neighborCheck 33633)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33633_9518 : (List.range' 9518 5).all (neighborCheck 33633)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33633_9523 : (List.range' 9523 5).all (neighborCheck 33633)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33633_9528 : (List.range' 9528 4).all (neighborCheck 33633)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33633 : (List.range' 33633 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33633 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 10 9
    (checked_append 9513 5 5 partners33633_9513 partners33633_9518)
    (checked_append 9523 5 4 partners33633_9523 partners33633_9528)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33634 : (List.range' 33634 1).all checkCoverage=true := indexed_coverage_range 33634 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33632 : (List.range' 33632 3).all checkCoverage=true :=
  (checked_append 33632 1 2
    cornerBlock33632
    (checked_append 33633 1 1 cornerCoverage33633 cornerBlock33634))
set_option maxRecDepth 20000 in
private theorem cornerBlock33635 : (List.range' 33635 1).all checkCoverage=true := indexed_coverage_range 33635 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33636_9513 : (List.range' 9513 5).all (neighborCheck 33636)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33636_9518 : (List.range' 9518 5).all (neighborCheck 33636)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33636_9523 : (List.range' 9523 5).all (neighborCheck 33636)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33636_9528 : (List.range' 9528 4).all (neighborCheck 33636)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33636 : (List.range' 33636 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33636 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 10 9
    (checked_append 9513 5 5 partners33636_9513 partners33636_9518)
    (checked_append 9523 5 4 partners33636_9523 partners33636_9528)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33637 : (List.range' 33637 1).all checkCoverage=true := indexed_coverage_range 33637 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33635 : (List.range' 33635 3).all checkCoverage=true :=
  (checked_append 33635 1 2
    cornerBlock33635
    (checked_append 33636 1 1 cornerCoverage33636 cornerBlock33637))
set_option maxRecDepth 20000 in
private theorem cornerBlock33638 : (List.range' 33638 1).all checkCoverage=true := indexed_coverage_range 33638 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33639_9513 : (List.range' 9513 5).all (neighborCheck 33639)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33639_9518 : (List.range' 9518 5).all (neighborCheck 33639)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33639_9523 : (List.range' 9523 5).all (neighborCheck 33639)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33639_9528 : (List.range' 9528 4).all (neighborCheck 33639)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33639 : (List.range' 33639 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33639 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 10 9
    (checked_append 9513 5 5 partners33639_9513 partners33639_9518)
    (checked_append 9523 5 4 partners33639_9523 partners33639_9528)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33640 : (List.range' 33640 1).all checkCoverage=true := indexed_coverage_range 33640 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33638 : (List.range' 33638 3).all checkCoverage=true :=
  (checked_append 33638 1 2
    cornerBlock33638
    (checked_append 33639 1 1 cornerCoverage33639 cornerBlock33640))
set_option maxRecDepth 20000 in
private theorem partners33641_7829 : (List.range' 7829 6).all (neighborCheck 33641)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33641_7835 : (List.range' 7835 5).all (neighborCheck 33641)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33641_7840 : (List.range' 7840 5).all (neighborCheck 33641)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33641_7845 : (List.range' 7845 2).all (neighborCheck 33641)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33641 : (List.range' 33641 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33641 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 6 5 partners33641_7829 partners33641_7835)
    (checked_append 7840 5 2 partners33641_7840 partners33641_7845)))

theorem coverRun33641 : (List.range' 33641 1).all checkCoverage=true :=
  cornerCoverage33641
theorem coverageStar62_3 (a : Nat) (lo : 33623≤a) (hi : a<33642) : checkCoverage a=true := by
  by_cases s33629 : a<33629
  ·
    by_cases s33625 : a<33625
    ·
      by_cases s33624 : a<33624
      ·
        exact List.all_eq_true.mp coverRun33623 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33627 : a<33627
      ·
        exact List.all_eq_true.mp coverRun33625 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33628 : a<33628
        ·
          exact List.all_eq_true.mp coverRun33627 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33628 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33635 : a<33635
    ·
      by_cases s33630 : a<33630
      ·
        exact List.all_eq_true.mp coverRun33629 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33632 : a<33632
        ·
          exact List.all_eq_true.mp coverRun33630 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33632 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33638 : a<33638
      ·
        exact List.all_eq_true.mp coverRun33635 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33641 : a<33641
        ·
          exact List.all_eq_true.mp coverRun33638 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33641 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
