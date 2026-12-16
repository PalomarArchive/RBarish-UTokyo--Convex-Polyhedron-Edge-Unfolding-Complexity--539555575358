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
private theorem partners26643_1681 : (List.range' 1681 23).all (neighborCheck 26643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26643_1704 : (List.range' 1704 5).all (neighborCheck 26643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26643_1709 : (List.range' 1709 5).all (neighborCheck 26643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26643_1714 : (List.range' 1714 5).all (neighborCheck 26643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26643_1719 : (List.range' 1719 5).all (neighborCheck 26643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26643_1724 : (List.range' 1724 5).all (neighborCheck 26643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26643_1729 : (List.range' 1729 5).all (neighborCheck 26643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26643_1734 : (List.range' 1734 5).all (neighborCheck 26643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26643_1739 : (List.range' 1739 5).all (neighborCheck 26643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26643_1744 : (List.range' 1744 21).all (neighborCheck 26643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26643 : (List.range' 26643 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26643 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26643_1681 partners26643_1704)
      (checked_append 1709 5 10
        partners26643_1709
        (checked_append 1714 5 5 partners26643_1714 partners26643_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26643_1724 partners26643_1729)
      (checked_append 1734 5 26
        partners26643_1734
        (checked_append 1739 5 21 partners26643_1739 partners26643_1744)))))

theorem coverRun26643 : (List.range' 26643 1).all checkCoverage=true :=
  cornerCoverage26643
set_option maxRecDepth 20000 in
theorem coverRun26644 : (List.range' 26644 2).all checkCoverage=true := indexed_coverage_range 26644 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26646_1681 : (List.range' 1681 23).all (neighborCheck 26646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26646_1704 : (List.range' 1704 5).all (neighborCheck 26646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26646_1709 : (List.range' 1709 5).all (neighborCheck 26646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26646_1714 : (List.range' 1714 5).all (neighborCheck 26646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26646_1719 : (List.range' 1719 5).all (neighborCheck 26646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26646_1724 : (List.range' 1724 5).all (neighborCheck 26646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26646_1729 : (List.range' 1729 5).all (neighborCheck 26646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26646_1734 : (List.range' 1734 5).all (neighborCheck 26646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26646_1739 : (List.range' 1739 5).all (neighborCheck 26646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26646_1744 : (List.range' 1744 21).all (neighborCheck 26646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26646 : (List.range' 26646 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26646 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26646_1681 partners26646_1704)
      (checked_append 1709 5 10
        partners26646_1709
        (checked_append 1714 5 5 partners26646_1714 partners26646_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26646_1724 partners26646_1729)
      (checked_append 1734 5 26
        partners26646_1734
        (checked_append 1739 5 21 partners26646_1739 partners26646_1744)))))

theorem coverRun26646 : (List.range' 26646 1).all checkCoverage=true :=
  cornerCoverage26646
set_option maxRecDepth 20000 in
theorem coverRun26647 : (List.range' 26647 2).all checkCoverage=true := indexed_coverage_range 26647 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26649_1681 : (List.range' 1681 23).all (neighborCheck 26649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26649_1704 : (List.range' 1704 5).all (neighborCheck 26649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26649_1709 : (List.range' 1709 5).all (neighborCheck 26649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26649_1714 : (List.range' 1714 5).all (neighborCheck 26649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26649_1719 : (List.range' 1719 5).all (neighborCheck 26649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26649_1724 : (List.range' 1724 5).all (neighborCheck 26649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26649_1729 : (List.range' 1729 5).all (neighborCheck 26649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26649_1734 : (List.range' 1734 5).all (neighborCheck 26649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26649_1739 : (List.range' 1739 5).all (neighborCheck 26649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26649_1744 : (List.range' 1744 21).all (neighborCheck 26649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26649 : (List.range' 26649 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26649 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26649_1681 partners26649_1704)
      (checked_append 1709 5 10
        partners26649_1709
        (checked_append 1714 5 5 partners26649_1714 partners26649_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26649_1724 partners26649_1729)
      (checked_append 1734 5 26
        partners26649_1734
        (checked_append 1739 5 21 partners26649_1739 partners26649_1744)))))

theorem coverRun26649 : (List.range' 26649 1).all checkCoverage=true :=
  cornerCoverage26649
set_option maxRecDepth 20000 in
theorem coverRun26650 : (List.range' 26650 16).all checkCoverage=true := indexed_coverage_range 26650 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26666 : (List.range' 26666 16).all checkCoverage=true := indexed_coverage_range 26666 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26682 : (List.range' 26682 16).all checkCoverage=true := indexed_coverage_range 26682 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26698 : (List.range' 26698 16).all checkCoverage=true := indexed_coverage_range 26698 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26714 : (List.range' 26714 16).all checkCoverage=true := indexed_coverage_range 26714 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26730 : (List.range' 26730 16).all checkCoverage=true := indexed_coverage_range 26730 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26746 : (List.range' 26746 16).all checkCoverage=true := indexed_coverage_range 26746 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26762 : (List.range' 26762 16).all checkCoverage=true := indexed_coverage_range 26762 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26778 : (List.range' 26778 16).all checkCoverage=true := indexed_coverage_range 26778 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26794 : (List.range' 26794 16).all checkCoverage=true := indexed_coverage_range 26794 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26810 : (List.range' 26810 13).all checkCoverage=true := indexed_coverage_range 26810 13 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar49_6 (a : Nat) (lo : 26643≤a) (hi : a<26823) : checkCoverage a=true := by
  by_cases s26698 : a<26698
  ·
    by_cases s26649 : a<26649
    ·
      by_cases s26646 : a<26646
      ·
        by_cases s26644 : a<26644
        ·
          exact List.all_eq_true.mp coverRun26643 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26647 : a<26647
        ·
          exact List.all_eq_true.mp coverRun26646 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26647 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26666 : a<26666
      ·
        by_cases s26650 : a<26650
        ·
          exact List.all_eq_true.mp coverRun26649 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26682 : a<26682
        ·
          exact List.all_eq_true.mp coverRun26666 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26762 : a<26762
    ·
      by_cases s26730 : a<26730
      ·
        by_cases s26714 : a<26714
        ·
          exact List.all_eq_true.mp coverRun26698 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26714 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26746 : a<26746
        ·
          exact List.all_eq_true.mp coverRun26730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26746 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26794 : a<26794
      ·
        by_cases s26778 : a<26778
        ·
          exact List.all_eq_true.mp coverRun26762 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26810 : a<26810
        ·
          exact List.all_eq_true.mp coverRun26794 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26810 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
