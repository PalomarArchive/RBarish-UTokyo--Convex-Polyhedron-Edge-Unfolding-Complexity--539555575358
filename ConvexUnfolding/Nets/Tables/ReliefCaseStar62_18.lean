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
private theorem partners33723_6467 : (List.range' 6467 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6472 : (List.range' 6472 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6477 : (List.range' 6477 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6482 : (List.range' 6482 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6487 : (List.range' 6487 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6492 : (List.range' 6492 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6497 : (List.range' 6497 6).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6503 : (List.range' 6503 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6508 : (List.range' 6508 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6513 : (List.range' 6513 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6518 : (List.range' 6518 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6523 : (List.range' 6523 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6528 : (List.range' 6528 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6533 : (List.range' 6533 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6538 : (List.range' 6538 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6543 : (List.range' 6543 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6548 : (List.range' 6548 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6553 : (List.range' 6553 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6558 : (List.range' 6558 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6563 : (List.range' 6563 5).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33723_6568 : (List.range' 6568 2).all (neighborCheck 33723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33723 : (List.range' 33723 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33723 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 25 26
      (checked_append 6467 10 15
        (checked_append 6467 5 5 partners33723_6467 partners33723_6472)
        (checked_append 6477 5 10
          partners33723_6477
          (checked_append 6482 5 5 partners33723_6482 partners33723_6487)))
      (checked_append 6492 11 15
        (checked_append 6492 5 6 partners33723_6492 partners33723_6497)
        (checked_append 6503 5 10
          partners33723_6503
          (checked_append 6508 5 5 partners33723_6508 partners33723_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33723_6518 partners33723_6523)
        (checked_append 6528 5 10
          partners33723_6528
          (checked_append 6533 5 5 partners33723_6533 partners33723_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33723_6543
          (checked_append 6548 5 5 partners33723_6548 partners33723_6553))
        (checked_append 6558 5 7
          partners33723_6558
          (checked_append 6563 5 2 partners33723_6563 partners33723_6568))))))

theorem coverRun33723 : (List.range' 33723 1).all checkCoverage=true :=
  cornerCoverage33723
set_option maxRecDepth 20000 in
private theorem cornerBlock33724 : (List.range' 33724 2).all checkCoverage=true := indexed_coverage_range 33724 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33726_7692 : (List.range' 7692 6).all (neighborCheck 33726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33726_7698 : (List.range' 7698 5).all (neighborCheck 33726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33726_7703 : (List.range' 7703 5).all (neighborCheck 33726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33726 : (List.range' 33726 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33726 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 6 10
    partners33726_7692
    (checked_append 7698 5 5 partners33726_7698 partners33726_7703)))

theorem coverRun33724 : (List.range' 33724 3).all checkCoverage=true :=
  (checked_append 33724 2 1 cornerBlock33724 cornerCoverage33726)
set_option maxRecDepth 20000 in
private theorem partners33727_7652 : (List.range' 7652 6).all (neighborCheck 33727)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33727_7658 : (List.range' 7658 5).all (neighborCheck 33727)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33727_7663 : (List.range' 7663 1).all (neighborCheck 33727)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33727 : (List.range' 33727 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33727 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 6 6
    partners33727_7652
    (checked_append 7658 5 1 partners33727_7658 partners33727_7663)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33728 : (List.range' 33728 1).all checkCoverage=true := indexed_coverage_range 33728 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33727 : (List.range' 33727 2).all checkCoverage=true :=
  (checked_append 33727 1 1 cornerCoverage33727 cornerBlock33728)
set_option maxRecDepth 20000 in
private theorem partners33729_7692 : (List.range' 7692 5).all (neighborCheck 33729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33729_7697 : (List.range' 7697 6).all (neighborCheck 33729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33729_7703 : (List.range' 7703 5).all (neighborCheck 33729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33729 : (List.range' 33729 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33729 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 5 11
    partners33729_7692
    (checked_append 7697 6 5 partners33729_7697 partners33729_7703)))

theorem coverRun33729 : (List.range' 33729 1).all checkCoverage=true :=
  cornerCoverage33729
set_option maxRecDepth 20000 in
private theorem partners33730_6989 : (List.range' 6989 6).all (neighborCheck 33730)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33730_6995 : (List.range' 6995 5).all (neighborCheck 33730)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33730_7000 : (List.range' 7000 5).all (neighborCheck 33730)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33730_7005 : (List.range' 7005 5).all (neighborCheck 33730)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33730 : (List.range' 33730 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33730 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 6 5 partners33730_6989 partners33730_6995)
    (checked_append 7000 5 5 partners33730_7000 partners33730_7005)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33731 : (List.range' 33731 1).all checkCoverage=true := indexed_coverage_range 33731 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33730 : (List.range' 33730 2).all checkCoverage=true :=
  (checked_append 33730 1 1 cornerCoverage33730 cornerBlock33731)
set_option maxRecDepth 20000 in
private theorem partners33732_7692 : (List.range' 7692 5).all (neighborCheck 33732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33732_7697 : (List.range' 7697 6).all (neighborCheck 33732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33732_7703 : (List.range' 7703 5).all (neighborCheck 33732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33732 : (List.range' 33732 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33732 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 5 11
    partners33732_7692
    (checked_append 7697 6 5 partners33732_7697 partners33732_7703)))

set_option maxRecDepth 20000 in
private theorem partners33733_7509 : (List.range' 7509 6).all (neighborCheck 33733)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33733_7515 : (List.range' 7515 5).all (neighborCheck 33733)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33733_7520 : (List.range' 7520 2).all (neighborCheck 33733)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33733 : (List.range' 33733 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33733 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 6 7
    partners33733_7509
    (checked_append 7515 5 2 partners33733_7515 partners33733_7520)))

theorem coverRun33732 : (List.range' 33732 2).all checkCoverage=true :=
  (checked_append 33732 1 1 cornerCoverage33732 cornerCoverage33733)
set_option maxRecDepth 20000 in
private theorem cornerBlock33734 : (List.range' 33734 1).all checkCoverage=true := indexed_coverage_range 33734 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33735_7692 : (List.range' 7692 5).all (neighborCheck 33735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33735_7697 : (List.range' 7697 6).all (neighborCheck 33735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33735_7703 : (List.range' 7703 5).all (neighborCheck 33735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33735 : (List.range' 33735 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33735 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 5 11
    partners33735_7692
    (checked_append 7697 6 5 partners33735_7697 partners33735_7703)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33736 : (List.range' 33736 1).all checkCoverage=true := indexed_coverage_range 33736 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33734 : (List.range' 33734 3).all checkCoverage=true :=
  (checked_append 33734 1 2
    cornerBlock33734
    (checked_append 33735 1 1 cornerCoverage33735 cornerBlock33736))
set_option maxRecDepth 20000 in
private theorem cornerBlock33737 : (List.range' 33737 1).all checkCoverage=true := indexed_coverage_range 33737 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33738_7692 : (List.range' 7692 5).all (neighborCheck 33738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33738_7697 : (List.range' 7697 6).all (neighborCheck 33738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33738_7703 : (List.range' 7703 5).all (neighborCheck 33738)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33738 : (List.range' 33738 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33738 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 5 11
    partners33738_7692
    (checked_append 7697 6 5 partners33738_7697 partners33738_7703)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33739 : (List.range' 33739 2).all checkCoverage=true := indexed_coverage_range 33739 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33737 : (List.range' 33737 4).all checkCoverage=true :=
  (checked_append 33737 1 3
    cornerBlock33737
    (checked_append 33738 1 2 cornerCoverage33738 cornerBlock33739))
set_option maxRecDepth 20000 in
private theorem partners33741_7692 : (List.range' 7692 5).all (neighborCheck 33741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33741_7697 : (List.range' 7697 6).all (neighborCheck 33741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33741_7703 : (List.range' 7703 5).all (neighborCheck 33741)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33741 : (List.range' 33741 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33741 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 5 11
    partners33741_7692
    (checked_append 7697 6 5 partners33741_7697 partners33741_7703)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33742 : (List.range' 33742 1).all checkCoverage=true := indexed_coverage_range 33742 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33741 : (List.range' 33741 2).all checkCoverage=true :=
  (checked_append 33741 1 1 cornerCoverage33741 cornerBlock33742)
set_option maxRecDepth 20000 in
private theorem partners33743_7509 : (List.range' 7509 6).all (neighborCheck 33743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33743_7515 : (List.range' 7515 5).all (neighborCheck 33743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33743_7520 : (List.range' 7520 2).all (neighborCheck 33743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33743 : (List.range' 33743 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33743 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 6 7
    partners33743_7509
    (checked_append 7515 5 2 partners33743_7515 partners33743_7520)))

set_option maxRecDepth 20000 in
private theorem partners33744_7692 : (List.range' 7692 5).all (neighborCheck 33744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33744_7697 : (List.range' 7697 5).all (neighborCheck 33744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33744_7702 : (List.range' 7702 6).all (neighborCheck 33744)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33744 : (List.range' 33744 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33744 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 5 11
    partners33744_7692
    (checked_append 7697 5 6 partners33744_7697 partners33744_7702)))

theorem coverRun33743 : (List.range' 33743 2).all checkCoverage=true :=
  (checked_append 33743 1 1 cornerCoverage33743 cornerCoverage33744)
set_option maxRecDepth 20000 in
theorem coverRun33745 : (List.range' 33745 2).all checkCoverage=true := indexed_coverage_range 33745 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_18 (a : Nat) (lo : 33723≤a) (hi : a<33747) : checkCoverage a=true := by
  by_cases s33732 : a<33732
  ·
    by_cases s33727 : a<33727
    ·
      by_cases s33724 : a<33724
      ·
        exact List.all_eq_true.mp coverRun33723 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33724 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33729 : a<33729
      ·
        exact List.all_eq_true.mp coverRun33727 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33730 : a<33730
        ·
          exact List.all_eq_true.mp coverRun33729 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33741 : a<33741
    ·
      by_cases s33734 : a<33734
      ·
        exact List.all_eq_true.mp coverRun33732 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33737 : a<33737
        ·
          exact List.all_eq_true.mp coverRun33734 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33737 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33743 : a<33743
      ·
        exact List.all_eq_true.mp coverRun33741 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33745 : a<33745
        ·
          exact List.all_eq_true.mp coverRun33743 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33745 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
