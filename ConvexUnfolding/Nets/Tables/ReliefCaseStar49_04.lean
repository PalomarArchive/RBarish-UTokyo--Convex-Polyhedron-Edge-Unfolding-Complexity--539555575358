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
private theorem partners26607_1681 : (List.range' 1681 23).all (neighborCheck 26607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26607_1704 : (List.range' 1704 5).all (neighborCheck 26607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26607_1709 : (List.range' 1709 5).all (neighborCheck 26607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26607_1714 : (List.range' 1714 5).all (neighborCheck 26607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26607_1719 : (List.range' 1719 5).all (neighborCheck 26607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26607_1724 : (List.range' 1724 5).all (neighborCheck 26607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26607_1729 : (List.range' 1729 5).all (neighborCheck 26607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26607_1734 : (List.range' 1734 5).all (neighborCheck 26607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26607_1739 : (List.range' 1739 5).all (neighborCheck 26607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26607_1744 : (List.range' 1744 21).all (neighborCheck 26607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26607 : (List.range' 26607 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26607 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26607_1681 partners26607_1704)
      (checked_append 1709 5 10
        partners26607_1709
        (checked_append 1714 5 5 partners26607_1714 partners26607_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26607_1724 partners26607_1729)
      (checked_append 1734 5 26
        partners26607_1734
        (checked_append 1739 5 21 partners26607_1739 partners26607_1744)))))

theorem coverRun26607 : (List.range' 26607 1).all checkCoverage=true :=
  cornerCoverage26607
set_option maxRecDepth 20000 in
theorem coverRun26608 : (List.range' 26608 2).all checkCoverage=true := indexed_coverage_range 26608 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26610_1681 : (List.range' 1681 23).all (neighborCheck 26610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26610_1704 : (List.range' 1704 5).all (neighborCheck 26610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26610_1709 : (List.range' 1709 5).all (neighborCheck 26610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26610_1714 : (List.range' 1714 5).all (neighborCheck 26610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26610_1719 : (List.range' 1719 5).all (neighborCheck 26610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26610_1724 : (List.range' 1724 5).all (neighborCheck 26610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26610_1729 : (List.range' 1729 5).all (neighborCheck 26610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26610_1734 : (List.range' 1734 5).all (neighborCheck 26610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26610_1739 : (List.range' 1739 5).all (neighborCheck 26610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26610_1744 : (List.range' 1744 21).all (neighborCheck 26610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26610 : (List.range' 26610 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26610 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26610_1681 partners26610_1704)
      (checked_append 1709 5 10
        partners26610_1709
        (checked_append 1714 5 5 partners26610_1714 partners26610_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26610_1724 partners26610_1729)
      (checked_append 1734 5 26
        partners26610_1734
        (checked_append 1739 5 21 partners26610_1739 partners26610_1744)))))

theorem coverRun26610 : (List.range' 26610 1).all checkCoverage=true :=
  cornerCoverage26610
set_option maxRecDepth 20000 in
theorem coverRun26611 : (List.range' 26611 2).all checkCoverage=true := indexed_coverage_range 26611 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26613_1681 : (List.range' 1681 23).all (neighborCheck 26613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26613_1704 : (List.range' 1704 5).all (neighborCheck 26613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26613_1709 : (List.range' 1709 5).all (neighborCheck 26613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26613_1714 : (List.range' 1714 5).all (neighborCheck 26613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26613_1719 : (List.range' 1719 5).all (neighborCheck 26613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26613_1724 : (List.range' 1724 5).all (neighborCheck 26613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26613_1729 : (List.range' 1729 5).all (neighborCheck 26613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26613_1734 : (List.range' 1734 5).all (neighborCheck 26613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26613_1739 : (List.range' 1739 5).all (neighborCheck 26613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26613_1744 : (List.range' 1744 21).all (neighborCheck 26613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26613 : (List.range' 26613 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26613 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26613_1681 partners26613_1704)
      (checked_append 1709 5 10
        partners26613_1709
        (checked_append 1714 5 5 partners26613_1714 partners26613_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26613_1724 partners26613_1729)
      (checked_append 1734 5 26
        partners26613_1734
        (checked_append 1739 5 21 partners26613_1739 partners26613_1744)))))

theorem coverRun26613 : (List.range' 26613 1).all checkCoverage=true :=
  cornerCoverage26613
set_option maxRecDepth 20000 in
theorem coverRun26614 : (List.range' 26614 2).all checkCoverage=true := indexed_coverage_range 26614 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26616_1681 : (List.range' 1681 23).all (neighborCheck 26616)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26616_1704 : (List.range' 1704 5).all (neighborCheck 26616)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26616_1709 : (List.range' 1709 5).all (neighborCheck 26616)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26616_1714 : (List.range' 1714 5).all (neighborCheck 26616)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26616_1719 : (List.range' 1719 5).all (neighborCheck 26616)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26616_1724 : (List.range' 1724 5).all (neighborCheck 26616)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26616_1729 : (List.range' 1729 5).all (neighborCheck 26616)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26616_1734 : (List.range' 1734 5).all (neighborCheck 26616)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26616_1739 : (List.range' 1739 5).all (neighborCheck 26616)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26616_1744 : (List.range' 1744 21).all (neighborCheck 26616)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26616 : (List.range' 26616 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26616 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26616_1681 partners26616_1704)
      (checked_append 1709 5 10
        partners26616_1709
        (checked_append 1714 5 5 partners26616_1714 partners26616_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26616_1724 partners26616_1729)
      (checked_append 1734 5 26
        partners26616_1734
        (checked_append 1739 5 21 partners26616_1739 partners26616_1744)))))

theorem coverRun26616 : (List.range' 26616 1).all checkCoverage=true :=
  cornerCoverage26616
set_option maxRecDepth 20000 in
theorem coverRun26617 : (List.range' 26617 2).all checkCoverage=true := indexed_coverage_range 26617 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26619_1681 : (List.range' 1681 23).all (neighborCheck 26619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26619_1704 : (List.range' 1704 5).all (neighborCheck 26619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26619_1709 : (List.range' 1709 5).all (neighborCheck 26619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26619_1714 : (List.range' 1714 5).all (neighborCheck 26619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26619_1719 : (List.range' 1719 5).all (neighborCheck 26619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26619_1724 : (List.range' 1724 5).all (neighborCheck 26619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26619_1729 : (List.range' 1729 5).all (neighborCheck 26619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26619_1734 : (List.range' 1734 5).all (neighborCheck 26619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26619_1739 : (List.range' 1739 5).all (neighborCheck 26619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26619_1744 : (List.range' 1744 21).all (neighborCheck 26619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26619 : (List.range' 26619 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26619 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26619_1681 partners26619_1704)
      (checked_append 1709 5 10
        partners26619_1709
        (checked_append 1714 5 5 partners26619_1714 partners26619_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26619_1724 partners26619_1729)
      (checked_append 1734 5 26
        partners26619_1734
        (checked_append 1739 5 21 partners26619_1739 partners26619_1744)))))

theorem coverRun26619 : (List.range' 26619 1).all checkCoverage=true :=
  cornerCoverage26619
set_option maxRecDepth 20000 in
theorem coverRun26620 : (List.range' 26620 2).all checkCoverage=true := indexed_coverage_range 26620 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26622_1681 : (List.range' 1681 23).all (neighborCheck 26622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26622_1704 : (List.range' 1704 5).all (neighborCheck 26622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26622_1709 : (List.range' 1709 5).all (neighborCheck 26622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26622_1714 : (List.range' 1714 5).all (neighborCheck 26622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26622_1719 : (List.range' 1719 5).all (neighborCheck 26622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26622_1724 : (List.range' 1724 5).all (neighborCheck 26622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26622_1729 : (List.range' 1729 5).all (neighborCheck 26622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26622_1734 : (List.range' 1734 5).all (neighborCheck 26622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26622_1739 : (List.range' 1739 5).all (neighborCheck 26622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26622_1744 : (List.range' 1744 21).all (neighborCheck 26622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26622 : (List.range' 26622 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26622 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26622_1681 partners26622_1704)
      (checked_append 1709 5 10
        partners26622_1709
        (checked_append 1714 5 5 partners26622_1714 partners26622_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26622_1724 partners26622_1729)
      (checked_append 1734 5 26
        partners26622_1734
        (checked_append 1739 5 21 partners26622_1739 partners26622_1744)))))

theorem coverRun26622 : (List.range' 26622 1).all checkCoverage=true :=
  cornerCoverage26622
set_option maxRecDepth 20000 in
theorem coverRun26623 : (List.range' 26623 2).all checkCoverage=true := indexed_coverage_range 26623 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar49_4 (a : Nat) (lo : 26607≤a) (hi : a<26625) : checkCoverage a=true := by
  by_cases s26616 : a<26616
  ·
    by_cases s26611 : a<26611
    ·
      by_cases s26608 : a<26608
      ·
        exact List.all_eq_true.mp coverRun26607 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26610 : a<26610
        ·
          exact List.all_eq_true.mp coverRun26608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26613 : a<26613
      ·
        exact List.all_eq_true.mp coverRun26611 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26614 : a<26614
        ·
          exact List.all_eq_true.mp coverRun26613 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26614 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26620 : a<26620
    ·
      by_cases s26617 : a<26617
      ·
        exact List.all_eq_true.mp coverRun26616 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26619 : a<26619
        ·
          exact List.all_eq_true.mp coverRun26617 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26619 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26622 : a<26622
      ·
        exact List.all_eq_true.mp coverRun26620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26623 : a<26623
        ·
          exact List.all_eq_true.mp coverRun26622 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26623 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
