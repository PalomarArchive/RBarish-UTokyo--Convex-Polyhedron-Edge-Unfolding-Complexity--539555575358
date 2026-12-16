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
private theorem partners33747_7692 : (List.range' 7692 5).all (neighborCheck 33747)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33747_7697 : (List.range' 7697 5).all (neighborCheck 33747)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33747_7702 : (List.range' 7702 6).all (neighborCheck 33747)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33747 : (List.range' 33747 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33747 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 5 11
    partners33747_7692
    (checked_append 7697 5 6 partners33747_7697 partners33747_7702)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33748 : (List.range' 33748 2).all checkCoverage=true := indexed_coverage_range 33748 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33747 : (List.range' 33747 3).all checkCoverage=true :=
  (checked_append 33747 1 2 cornerCoverage33747 cornerBlock33748)
set_option maxRecDepth 20000 in
private theorem partners33750_7692 : (List.range' 7692 5).all (neighborCheck 33750)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33750_7697 : (List.range' 7697 5).all (neighborCheck 33750)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33750_7702 : (List.range' 7702 6).all (neighborCheck 33750)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33750 : (List.range' 33750 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33750 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 5 11
    partners33750_7692
    (checked_append 7697 5 6 partners33750_7697 partners33750_7702)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33751 : (List.range' 33751 2).all checkCoverage=true := indexed_coverage_range 33751 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33750 : (List.range' 33750 3).all checkCoverage=true :=
  (checked_append 33750 1 2 cornerCoverage33750 cornerBlock33751)
set_option maxRecDepth 20000 in
private theorem partners33753_7692 : (List.range' 7692 5).all (neighborCheck 33753)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33753_7697 : (List.range' 7697 5).all (neighborCheck 33753)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33753_7702 : (List.range' 7702 6).all (neighborCheck 33753)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33753 : (List.range' 33753 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33753 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 5 11
    partners33753_7692
    (checked_append 7697 5 6 partners33753_7697 partners33753_7702)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33754 : (List.range' 33754 2).all checkCoverage=true := indexed_coverage_range 33754 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33753 : (List.range' 33753 3).all checkCoverage=true :=
  (checked_append 33753 1 2 cornerCoverage33753 cornerBlock33754)
set_option maxRecDepth 20000 in
private theorem partners33756_7692 : (List.range' 7692 5).all (neighborCheck 33756)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33756_7697 : (List.range' 7697 5).all (neighborCheck 33756)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33756_7702 : (List.range' 7702 6).all (neighborCheck 33756)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33756 : (List.range' 33756 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33756 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 5 11
    partners33756_7692
    (checked_append 7697 5 6 partners33756_7697 partners33756_7702)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33757 : (List.range' 33757 2).all checkCoverage=true := indexed_coverage_range 33757 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33756 : (List.range' 33756 3).all checkCoverage=true :=
  (checked_append 33756 1 2 cornerCoverage33756 cornerBlock33757)
set_option maxRecDepth 20000 in
private theorem partners33759_7652 : (List.range' 7652 6).all (neighborCheck 33759)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33759_7658 : (List.range' 7658 5).all (neighborCheck 33759)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33759_7663 : (List.range' 7663 1).all (neighborCheck 33759)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33759 : (List.range' 33759 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33759 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 6 6
    partners33759_7652
    (checked_append 7658 5 1 partners33759_7658 partners33759_7663)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33760 : (List.range' 33760 2).all checkCoverage=true := indexed_coverage_range 33760 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33759 : (List.range' 33759 3).all checkCoverage=true :=
  (checked_append 33759 1 2 cornerCoverage33759 cornerBlock33760)
set_option maxRecDepth 20000 in
private theorem partners33762_7652 : (List.range' 7652 5).all (neighborCheck 33762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33762_7657 : (List.range' 7657 6).all (neighborCheck 33762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33762_7663 : (List.range' 7663 1).all (neighborCheck 33762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33762 : (List.range' 33762 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33762 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 5 7
    partners33762_7652
    (checked_append 7657 6 1 partners33762_7657 partners33762_7663)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33763 : (List.range' 33763 2).all checkCoverage=true := indexed_coverage_range 33763 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33762 : (List.range' 33762 3).all checkCoverage=true :=
  (checked_append 33762 1 2 cornerCoverage33762 cornerBlock33763)
set_option maxRecDepth 20000 in
private theorem partners33765_7652 : (List.range' 7652 5).all (neighborCheck 33765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33765_7657 : (List.range' 7657 6).all (neighborCheck 33765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33765_7663 : (List.range' 7663 1).all (neighborCheck 33765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33765 : (List.range' 33765 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33765 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 5 7
    partners33765_7652
    (checked_append 7657 6 1 partners33765_7657 partners33765_7663)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33766 : (List.range' 33766 2).all checkCoverage=true := indexed_coverage_range 33766 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33765 : (List.range' 33765 3).all checkCoverage=true :=
  (checked_append 33765 1 2 cornerCoverage33765 cornerBlock33766)
set_option maxRecDepth 20000 in
private theorem partners33768_7652 : (List.range' 7652 5).all (neighborCheck 33768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33768_7657 : (List.range' 7657 6).all (neighborCheck 33768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33768_7663 : (List.range' 7663 1).all (neighborCheck 33768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33768 : (List.range' 33768 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33768 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 5 7
    partners33768_7652
    (checked_append 7657 6 1 partners33768_7657 partners33768_7663)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33769 : (List.range' 33769 2).all checkCoverage=true := indexed_coverage_range 33769 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33771_7652 : (List.range' 7652 5).all (neighborCheck 33771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33771_7657 : (List.range' 7657 6).all (neighborCheck 33771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33771_7663 : (List.range' 7663 1).all (neighborCheck 33771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33771 : (List.range' 33771 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33771 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 5 7
    partners33771_7652
    (checked_append 7657 6 1 partners33771_7657 partners33771_7663)))

theorem coverRun33768 : (List.range' 33768 4).all checkCoverage=true :=
  (checked_append 33768 1 3
    cornerCoverage33768
    (checked_append 33769 2 1 cornerBlock33769 cornerCoverage33771))
set_option maxRecDepth 20000 in
private theorem cornerBlock33772 : (List.range' 33772 2).all checkCoverage=true := indexed_coverage_range 33772 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33774_7652 : (List.range' 7652 5).all (neighborCheck 33774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33774_7657 : (List.range' 7657 6).all (neighborCheck 33774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33774_7663 : (List.range' 7663 1).all (neighborCheck 33774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33774 : (List.range' 33774 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33774 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 5 7
    partners33774_7652
    (checked_append 7657 6 1 partners33774_7657 partners33774_7663)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33775 : (List.range' 33775 2).all checkCoverage=true := indexed_coverage_range 33775 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33772 : (List.range' 33772 5).all checkCoverage=true :=
  (checked_append 33772 2 3
    cornerBlock33772
    (checked_append 33774 1 2 cornerCoverage33774 cornerBlock33775))
set_option maxRecDepth 20000 in
private theorem partners33777_7652 : (List.range' 7652 5).all (neighborCheck 33777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33777_7657 : (List.range' 7657 5).all (neighborCheck 33777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33777_7662 : (List.range' 7662 2).all (neighborCheck 33777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33777 : (List.range' 33777 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33777 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 5 7
    partners33777_7652
    (checked_append 7657 5 2 partners33777_7657 partners33777_7662)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33778 : (List.range' 33778 4).all checkCoverage=true := indexed_coverage_range 33778 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33777 : (List.range' 33777 5).all checkCoverage=true :=
  (checked_append 33777 1 4 cornerCoverage33777 cornerBlock33778)
set_option maxRecDepth 20000 in
theorem coverRun33782 : (List.range' 33782 4).all checkCoverage=true := indexed_coverage_range 33782 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33786_7829 : (List.range' 7829 6).all (neighborCheck 33786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33786_7835 : (List.range' 7835 5).all (neighborCheck 33786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33786_7840 : (List.range' 7840 5).all (neighborCheck 33786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33786_7845 : (List.range' 7845 2).all (neighborCheck 33786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33786 : (List.range' 33786 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33786 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 6 5 partners33786_7829 partners33786_7835)
    (checked_append 7840 5 2 partners33786_7840 partners33786_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33787 : (List.range' 33787 1).all checkCoverage=true := indexed_coverage_range 33787 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33786 : (List.range' 33786 2).all checkCoverage=true :=
  (checked_append 33786 1 1 cornerCoverage33786 cornerBlock33787)
set_option maxRecDepth 20000 in
private theorem cornerBlock33788 : (List.range' 33788 1).all checkCoverage=true := indexed_coverage_range 33788 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33789_7829 : (List.range' 7829 6).all (neighborCheck 33789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33789_7835 : (List.range' 7835 5).all (neighborCheck 33789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33789_7840 : (List.range' 7840 5).all (neighborCheck 33789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33789_7845 : (List.range' 7845 2).all (neighborCheck 33789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33789 : (List.range' 33789 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33789 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 6 5 partners33789_7829 partners33789_7835)
    (checked_append 7840 5 2 partners33789_7840 partners33789_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33790 : (List.range' 33790 1).all checkCoverage=true := indexed_coverage_range 33790 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33788 : (List.range' 33788 3).all checkCoverage=true :=
  (checked_append 33788 1 2
    cornerBlock33788
    (checked_append 33789 1 1 cornerCoverage33789 cornerBlock33790))
set_option maxRecDepth 20000 in
private theorem cornerBlock33791 : (List.range' 33791 1).all checkCoverage=true := indexed_coverage_range 33791 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33792_7829 : (List.range' 7829 5).all (neighborCheck 33792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33792_7834 : (List.range' 7834 6).all (neighborCheck 33792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33792_7840 : (List.range' 7840 5).all (neighborCheck 33792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33792_7845 : (List.range' 7845 2).all (neighborCheck 33792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33792 : (List.range' 33792 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33792 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 5 6 partners33792_7829 partners33792_7834)
    (checked_append 7840 5 2 partners33792_7840 partners33792_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33793 : (List.range' 33793 1).all checkCoverage=true := indexed_coverage_range 33793 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33791 : (List.range' 33791 3).all checkCoverage=true :=
  (checked_append 33791 1 2
    cornerBlock33791
    (checked_append 33792 1 1 cornerCoverage33792 cornerBlock33793))
set_option maxRecDepth 20000 in
theorem coverRun33794 : (List.range' 33794 1).all checkCoverage=true := indexed_coverage_range 33794 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_19 (a : Nat) (lo : 33747≤a) (hi : a<33795) : checkCoverage a=true := by
  by_cases s33768 : a<33768
  ·
    by_cases s33756 : a<33756
    ·
      by_cases s33750 : a<33750
      ·
        exact List.all_eq_true.mp coverRun33747 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33753 : a<33753
        ·
          exact List.all_eq_true.mp coverRun33750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33753 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33762 : a<33762
      ·
        by_cases s33759 : a<33759
        ·
          exact List.all_eq_true.mp coverRun33756 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33759 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33765 : a<33765
        ·
          exact List.all_eq_true.mp coverRun33762 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33765 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33786 : a<33786
    ·
      by_cases s33777 : a<33777
      ·
        by_cases s33772 : a<33772
        ·
          exact List.all_eq_true.mp coverRun33768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33772 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33782 : a<33782
        ·
          exact List.all_eq_true.mp coverRun33777 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33782 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33791 : a<33791
      ·
        by_cases s33788 : a<33788
        ·
          exact List.all_eq_true.mp coverRun33786 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33794 : a<33794
        ·
          exact List.all_eq_true.mp coverRun33791 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33794 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
