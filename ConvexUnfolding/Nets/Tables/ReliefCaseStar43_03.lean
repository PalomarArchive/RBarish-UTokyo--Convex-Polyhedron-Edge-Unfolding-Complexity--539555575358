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
theorem coverRun23523 : (List.range' 23523 16).all checkCoverage=true := indexed_coverage_range 23523 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23539 : (List.range' 23539 16).all checkCoverage=true := indexed_coverage_range 23539 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23555 : (List.range' 23555 16).all checkCoverage=true := indexed_coverage_range 23555 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23571 : (List.range' 23571 16).all checkCoverage=true := indexed_coverage_range 23571 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23587 : (List.range' 23587 16).all checkCoverage=true := indexed_coverage_range 23587 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23603 : (List.range' 23603 16).all checkCoverage=true := indexed_coverage_range 23603 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23619 : (List.range' 23619 16).all checkCoverage=true := indexed_coverage_range 23619 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23635 : (List.range' 23635 16).all checkCoverage=true := indexed_coverage_range 23635 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23651 : (List.range' 23651 10).all checkCoverage=true := indexed_coverage_range 23651 10 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners23661_1681 : (List.range' 1681 23).all (neighborCheck 23661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23661_1704 : (List.range' 1704 5).all (neighborCheck 23661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23661_1709 : (List.range' 1709 5).all (neighborCheck 23661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23661_1714 : (List.range' 1714 5).all (neighborCheck 23661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23661_1719 : (List.range' 1719 5).all (neighborCheck 23661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23661_1724 : (List.range' 1724 5).all (neighborCheck 23661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23661_1729 : (List.range' 1729 5).all (neighborCheck 23661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23661_1734 : (List.range' 1734 5).all (neighborCheck 23661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23661_1739 : (List.range' 1739 5).all (neighborCheck 23661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners23661_1744 : (List.range' 1744 21).all (neighborCheck 23661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage23661 : (List.range' 23661 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 23661 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners23661_1681 partners23661_1704)
      (checked_append 1709 5 10
        partners23661_1709
        (checked_append 1714 5 5 partners23661_1714 partners23661_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners23661_1724 partners23661_1729)
      (checked_append 1734 5 26
        partners23661_1734
        (checked_append 1739 5 21 partners23661_1739 partners23661_1744)))))

theorem coverRun23661 : (List.range' 23661 1).all checkCoverage=true :=
  cornerCoverage23661
set_option maxRecDepth 20000 in
theorem coverRun23662 : (List.range' 23662 16).all checkCoverage=true := indexed_coverage_range 23662 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23678 : (List.range' 23678 16).all checkCoverage=true := indexed_coverage_range 23678 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23694 : (List.range' 23694 9).all checkCoverage=true := indexed_coverage_range 23694 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar43_3 (a : Nat) (lo : 23523≤a) (hi : a<23703) : checkCoverage a=true := by
  by_cases s23619 : a<23619
  ·
    by_cases s23571 : a<23571
    ·
      by_cases s23539 : a<23539
      ·
        exact List.all_eq_true.mp coverRun23523 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23555 : a<23555
        ·
          exact List.all_eq_true.mp coverRun23539 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23555 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23587 : a<23587
      ·
        exact List.all_eq_true.mp coverRun23571 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23603 : a<23603
        ·
          exact List.all_eq_true.mp coverRun23587 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23603 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s23661 : a<23661
    ·
      by_cases s23635 : a<23635
      ·
        exact List.all_eq_true.mp coverRun23619 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23651 : a<23651
        ·
          exact List.all_eq_true.mp coverRun23635 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23651 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23678 : a<23678
      ·
        by_cases s23662 : a<23662
        ·
          exact List.all_eq_true.mp coverRun23661 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23662 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23694 : a<23694
        ·
          exact List.all_eq_true.mp coverRun23678 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun23694 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
