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
private theorem partners26625_1681 : (List.range' 1681 23).all (neighborCheck 26625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26625_1704 : (List.range' 1704 5).all (neighborCheck 26625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26625_1709 : (List.range' 1709 5).all (neighborCheck 26625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26625_1714 : (List.range' 1714 5).all (neighborCheck 26625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26625_1719 : (List.range' 1719 5).all (neighborCheck 26625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26625_1724 : (List.range' 1724 5).all (neighborCheck 26625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26625_1729 : (List.range' 1729 5).all (neighborCheck 26625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26625_1734 : (List.range' 1734 5).all (neighborCheck 26625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26625_1739 : (List.range' 1739 5).all (neighborCheck 26625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26625_1744 : (List.range' 1744 21).all (neighborCheck 26625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26625 : (List.range' 26625 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26625 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26625_1681 partners26625_1704)
      (checked_append 1709 5 10
        partners26625_1709
        (checked_append 1714 5 5 partners26625_1714 partners26625_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26625_1724 partners26625_1729)
      (checked_append 1734 5 26
        partners26625_1734
        (checked_append 1739 5 21 partners26625_1739 partners26625_1744)))))

theorem coverRun26625 : (List.range' 26625 1).all checkCoverage=true :=
  cornerCoverage26625
set_option maxRecDepth 20000 in
theorem coverRun26626 : (List.range' 26626 2).all checkCoverage=true := indexed_coverage_range 26626 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26628_1681 : (List.range' 1681 23).all (neighborCheck 26628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26628_1704 : (List.range' 1704 5).all (neighborCheck 26628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26628_1709 : (List.range' 1709 5).all (neighborCheck 26628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26628_1714 : (List.range' 1714 5).all (neighborCheck 26628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26628_1719 : (List.range' 1719 5).all (neighborCheck 26628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26628_1724 : (List.range' 1724 5).all (neighborCheck 26628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26628_1729 : (List.range' 1729 5).all (neighborCheck 26628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26628_1734 : (List.range' 1734 5).all (neighborCheck 26628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26628_1739 : (List.range' 1739 5).all (neighborCheck 26628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26628_1744 : (List.range' 1744 21).all (neighborCheck 26628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26628 : (List.range' 26628 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26628 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26628_1681 partners26628_1704)
      (checked_append 1709 5 10
        partners26628_1709
        (checked_append 1714 5 5 partners26628_1714 partners26628_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26628_1724 partners26628_1729)
      (checked_append 1734 5 26
        partners26628_1734
        (checked_append 1739 5 21 partners26628_1739 partners26628_1744)))))

theorem coverRun26628 : (List.range' 26628 1).all checkCoverage=true :=
  cornerCoverage26628
set_option maxRecDepth 20000 in
theorem coverRun26629 : (List.range' 26629 2).all checkCoverage=true := indexed_coverage_range 26629 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26631_1681 : (List.range' 1681 23).all (neighborCheck 26631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26631_1704 : (List.range' 1704 5).all (neighborCheck 26631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26631_1709 : (List.range' 1709 5).all (neighborCheck 26631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26631_1714 : (List.range' 1714 5).all (neighborCheck 26631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26631_1719 : (List.range' 1719 5).all (neighborCheck 26631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26631_1724 : (List.range' 1724 5).all (neighborCheck 26631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26631_1729 : (List.range' 1729 5).all (neighborCheck 26631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26631_1734 : (List.range' 1734 5).all (neighborCheck 26631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26631_1739 : (List.range' 1739 5).all (neighborCheck 26631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26631_1744 : (List.range' 1744 21).all (neighborCheck 26631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26631 : (List.range' 26631 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26631 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26631_1681 partners26631_1704)
      (checked_append 1709 5 10
        partners26631_1709
        (checked_append 1714 5 5 partners26631_1714 partners26631_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26631_1724 partners26631_1729)
      (checked_append 1734 5 26
        partners26631_1734
        (checked_append 1739 5 21 partners26631_1739 partners26631_1744)))))

theorem coverRun26631 : (List.range' 26631 1).all checkCoverage=true :=
  cornerCoverage26631
set_option maxRecDepth 20000 in
theorem coverRun26632 : (List.range' 26632 2).all checkCoverage=true := indexed_coverage_range 26632 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26634_1681 : (List.range' 1681 23).all (neighborCheck 26634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26634_1704 : (List.range' 1704 5).all (neighborCheck 26634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26634_1709 : (List.range' 1709 5).all (neighborCheck 26634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26634_1714 : (List.range' 1714 5).all (neighborCheck 26634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26634_1719 : (List.range' 1719 5).all (neighborCheck 26634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26634_1724 : (List.range' 1724 5).all (neighborCheck 26634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26634_1729 : (List.range' 1729 5).all (neighborCheck 26634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26634_1734 : (List.range' 1734 5).all (neighborCheck 26634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26634_1739 : (List.range' 1739 5).all (neighborCheck 26634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26634_1744 : (List.range' 1744 21).all (neighborCheck 26634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26634 : (List.range' 26634 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26634 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26634_1681 partners26634_1704)
      (checked_append 1709 5 10
        partners26634_1709
        (checked_append 1714 5 5 partners26634_1714 partners26634_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26634_1724 partners26634_1729)
      (checked_append 1734 5 26
        partners26634_1734
        (checked_append 1739 5 21 partners26634_1739 partners26634_1744)))))

theorem coverRun26634 : (List.range' 26634 1).all checkCoverage=true :=
  cornerCoverage26634
set_option maxRecDepth 20000 in
theorem coverRun26635 : (List.range' 26635 2).all checkCoverage=true := indexed_coverage_range 26635 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26637_1681 : (List.range' 1681 23).all (neighborCheck 26637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26637_1704 : (List.range' 1704 5).all (neighborCheck 26637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26637_1709 : (List.range' 1709 5).all (neighborCheck 26637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26637_1714 : (List.range' 1714 5).all (neighborCheck 26637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26637_1719 : (List.range' 1719 5).all (neighborCheck 26637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26637_1724 : (List.range' 1724 5).all (neighborCheck 26637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26637_1729 : (List.range' 1729 5).all (neighborCheck 26637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26637_1734 : (List.range' 1734 5).all (neighborCheck 26637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26637_1739 : (List.range' 1739 5).all (neighborCheck 26637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26637_1744 : (List.range' 1744 21).all (neighborCheck 26637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26637 : (List.range' 26637 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26637 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26637_1681 partners26637_1704)
      (checked_append 1709 5 10
        partners26637_1709
        (checked_append 1714 5 5 partners26637_1714 partners26637_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26637_1724 partners26637_1729)
      (checked_append 1734 5 26
        partners26637_1734
        (checked_append 1739 5 21 partners26637_1739 partners26637_1744)))))

theorem coverRun26637 : (List.range' 26637 1).all checkCoverage=true :=
  cornerCoverage26637
set_option maxRecDepth 20000 in
theorem coverRun26638 : (List.range' 26638 2).all checkCoverage=true := indexed_coverage_range 26638 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26640_1681 : (List.range' 1681 23).all (neighborCheck 26640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26640_1704 : (List.range' 1704 5).all (neighborCheck 26640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26640_1709 : (List.range' 1709 5).all (neighborCheck 26640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26640_1714 : (List.range' 1714 5).all (neighborCheck 26640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26640_1719 : (List.range' 1719 5).all (neighborCheck 26640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26640_1724 : (List.range' 1724 5).all (neighborCheck 26640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26640_1729 : (List.range' 1729 5).all (neighborCheck 26640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26640_1734 : (List.range' 1734 5).all (neighborCheck 26640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26640_1739 : (List.range' 1739 5).all (neighborCheck 26640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26640_1744 : (List.range' 1744 21).all (neighborCheck 26640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26640 : (List.range' 26640 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26640 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26640_1681 partners26640_1704)
      (checked_append 1709 5 10
        partners26640_1709
        (checked_append 1714 5 5 partners26640_1714 partners26640_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26640_1724 partners26640_1729)
      (checked_append 1734 5 26
        partners26640_1734
        (checked_append 1739 5 21 partners26640_1739 partners26640_1744)))))

theorem coverRun26640 : (List.range' 26640 1).all checkCoverage=true :=
  cornerCoverage26640
set_option maxRecDepth 20000 in
theorem coverRun26641 : (List.range' 26641 2).all checkCoverage=true := indexed_coverage_range 26641 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar49_5 (a : Nat) (lo : 26625≤a) (hi : a<26643) : checkCoverage a=true := by
  by_cases s26634 : a<26634
  ·
    by_cases s26629 : a<26629
    ·
      by_cases s26626 : a<26626
      ·
        exact List.all_eq_true.mp coverRun26625 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26628 : a<26628
        ·
          exact List.all_eq_true.mp coverRun26626 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26628 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26631 : a<26631
      ·
        exact List.all_eq_true.mp coverRun26629 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26632 : a<26632
        ·
          exact List.all_eq_true.mp coverRun26631 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26632 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26638 : a<26638
    ·
      by_cases s26635 : a<26635
      ·
        exact List.all_eq_true.mp coverRun26634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26637 : a<26637
        ·
          exact List.all_eq_true.mp coverRun26635 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26637 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26640 : a<26640
      ·
        exact List.all_eq_true.mp coverRun26638 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26641 : a<26641
        ·
          exact List.all_eq_true.mp coverRun26640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26641 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
