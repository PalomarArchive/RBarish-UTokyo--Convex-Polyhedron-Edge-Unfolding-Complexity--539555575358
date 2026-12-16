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
private theorem partners31587_1681 : (List.range' 1681 6).all (neighborCheck 31587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31587_1687 : (List.range' 1687 5).all (neighborCheck 31587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31587_1692 : (List.range' 1692 5).all (neighborCheck 31587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31587_1697 : (List.range' 1697 30).all (neighborCheck 31587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31587_1727 : (List.range' 1727 26).all (neighborCheck 31587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31587_1753 : (List.range' 1753 5).all (neighborCheck 31587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31587_1758 : (List.range' 1758 5).all (neighborCheck 31587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31587_1763 : (List.range' 1763 2).all (neighborCheck 31587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31587 : (List.range' 31587 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31587 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31587_1681 partners31587_1687)
      (checked_append 1692 5 30 partners31587_1692 partners31587_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31587_1727 partners31587_1753)
      (checked_append 1758 5 2 partners31587_1758 partners31587_1763))))

theorem coverRun31587 : (List.range' 31587 1).all checkCoverage=true :=
  cornerCoverage31587
set_option maxRecDepth 20000 in
theorem coverRun31588 : (List.range' 31588 2).all checkCoverage=true := indexed_coverage_range 31588 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31590_1681 : (List.range' 1681 6).all (neighborCheck 31590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31590_1687 : (List.range' 1687 5).all (neighborCheck 31590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31590_1692 : (List.range' 1692 5).all (neighborCheck 31590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31590_1697 : (List.range' 1697 30).all (neighborCheck 31590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31590_1727 : (List.range' 1727 26).all (neighborCheck 31590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31590_1753 : (List.range' 1753 5).all (neighborCheck 31590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31590_1758 : (List.range' 1758 5).all (neighborCheck 31590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31590_1763 : (List.range' 1763 2).all (neighborCheck 31590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31590 : (List.range' 31590 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31590 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31590_1681 partners31590_1687)
      (checked_append 1692 5 30 partners31590_1692 partners31590_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31590_1727 partners31590_1753)
      (checked_append 1758 5 2 partners31590_1758 partners31590_1763))))

theorem coverRun31590 : (List.range' 31590 1).all checkCoverage=true :=
  cornerCoverage31590
set_option maxRecDepth 20000 in
theorem coverRun31591 : (List.range' 31591 2).all checkCoverage=true := indexed_coverage_range 31591 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31593_1681 : (List.range' 1681 6).all (neighborCheck 31593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31593_1687 : (List.range' 1687 5).all (neighborCheck 31593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31593_1692 : (List.range' 1692 5).all (neighborCheck 31593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31593_1697 : (List.range' 1697 30).all (neighborCheck 31593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31593_1727 : (List.range' 1727 26).all (neighborCheck 31593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31593_1753 : (List.range' 1753 5).all (neighborCheck 31593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31593_1758 : (List.range' 1758 5).all (neighborCheck 31593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31593_1763 : (List.range' 1763 2).all (neighborCheck 31593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31593 : (List.range' 31593 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31593 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31593_1681 partners31593_1687)
      (checked_append 1692 5 30 partners31593_1692 partners31593_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31593_1727 partners31593_1753)
      (checked_append 1758 5 2 partners31593_1758 partners31593_1763))))

theorem coverRun31593 : (List.range' 31593 1).all checkCoverage=true :=
  cornerCoverage31593
set_option maxRecDepth 20000 in
theorem coverRun31594 : (List.range' 31594 2).all checkCoverage=true := indexed_coverage_range 31594 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31596_1681 : (List.range' 1681 6).all (neighborCheck 31596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31596_1687 : (List.range' 1687 5).all (neighborCheck 31596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31596_1692 : (List.range' 1692 5).all (neighborCheck 31596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31596_1697 : (List.range' 1697 30).all (neighborCheck 31596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31596_1727 : (List.range' 1727 26).all (neighborCheck 31596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31596_1753 : (List.range' 1753 5).all (neighborCheck 31596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31596_1758 : (List.range' 1758 5).all (neighborCheck 31596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31596_1763 : (List.range' 1763 2).all (neighborCheck 31596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31596 : (List.range' 31596 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31596 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31596_1681 partners31596_1687)
      (checked_append 1692 5 30 partners31596_1692 partners31596_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31596_1727 partners31596_1753)
      (checked_append 1758 5 2 partners31596_1758 partners31596_1763))))

theorem coverRun31596 : (List.range' 31596 1).all checkCoverage=true :=
  cornerCoverage31596
set_option maxRecDepth 20000 in
theorem coverRun31597 : (List.range' 31597 2).all checkCoverage=true := indexed_coverage_range 31597 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31599_1681 : (List.range' 1681 6).all (neighborCheck 31599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31599_1687 : (List.range' 1687 5).all (neighborCheck 31599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31599_1692 : (List.range' 1692 5).all (neighborCheck 31599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31599_1697 : (List.range' 1697 30).all (neighborCheck 31599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31599_1727 : (List.range' 1727 26).all (neighborCheck 31599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31599_1753 : (List.range' 1753 5).all (neighborCheck 31599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31599_1758 : (List.range' 1758 5).all (neighborCheck 31599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31599_1763 : (List.range' 1763 2).all (neighborCheck 31599)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31599 : (List.range' 31599 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31599 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31599_1681 partners31599_1687)
      (checked_append 1692 5 30 partners31599_1692 partners31599_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31599_1727 partners31599_1753)
      (checked_append 1758 5 2 partners31599_1758 partners31599_1763))))

theorem coverRun31599 : (List.range' 31599 1).all checkCoverage=true :=
  cornerCoverage31599
set_option maxRecDepth 20000 in
theorem coverRun31600 : (List.range' 31600 2).all checkCoverage=true := indexed_coverage_range 31600 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31602_1681 : (List.range' 1681 6).all (neighborCheck 31602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31602_1687 : (List.range' 1687 5).all (neighborCheck 31602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31602_1692 : (List.range' 1692 5).all (neighborCheck 31602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31602_1697 : (List.range' 1697 30).all (neighborCheck 31602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31602_1727 : (List.range' 1727 26).all (neighborCheck 31602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31602_1753 : (List.range' 1753 5).all (neighborCheck 31602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31602_1758 : (List.range' 1758 5).all (neighborCheck 31602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31602_1763 : (List.range' 1763 2).all (neighborCheck 31602)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31602 : (List.range' 31602 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31602 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31602_1681 partners31602_1687)
      (checked_append 1692 5 30 partners31602_1692 partners31602_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31602_1727 partners31602_1753)
      (checked_append 1758 5 2 partners31602_1758 partners31602_1763))))

theorem coverRun31602 : (List.range' 31602 1).all checkCoverage=true :=
  cornerCoverage31602
set_option maxRecDepth 20000 in
theorem coverRun31603 : (List.range' 31603 2).all checkCoverage=true := indexed_coverage_range 31603 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31605_1681 : (List.range' 1681 6).all (neighborCheck 31605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31605_1687 : (List.range' 1687 5).all (neighborCheck 31605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31605_1692 : (List.range' 1692 5).all (neighborCheck 31605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31605_1697 : (List.range' 1697 30).all (neighborCheck 31605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31605_1727 : (List.range' 1727 26).all (neighborCheck 31605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31605_1753 : (List.range' 1753 5).all (neighborCheck 31605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31605_1758 : (List.range' 1758 5).all (neighborCheck 31605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31605_1763 : (List.range' 1763 2).all (neighborCheck 31605)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31605 : (List.range' 31605 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31605 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31605_1681 partners31605_1687)
      (checked_append 1692 5 30 partners31605_1692 partners31605_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31605_1727 partners31605_1753)
      (checked_append 1758 5 2 partners31605_1758 partners31605_1763))))

theorem coverRun31605 : (List.range' 31605 1).all checkCoverage=true :=
  cornerCoverage31605
set_option maxRecDepth 20000 in
theorem coverRun31606 : (List.range' 31606 2).all checkCoverage=true := indexed_coverage_range 31606 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31608_1681 : (List.range' 1681 6).all (neighborCheck 31608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31608_1687 : (List.range' 1687 5).all (neighborCheck 31608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31608_1692 : (List.range' 1692 5).all (neighborCheck 31608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31608_1697 : (List.range' 1697 30).all (neighborCheck 31608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31608_1727 : (List.range' 1727 26).all (neighborCheck 31608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31608_1753 : (List.range' 1753 5).all (neighborCheck 31608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31608_1758 : (List.range' 1758 5).all (neighborCheck 31608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31608_1763 : (List.range' 1763 2).all (neighborCheck 31608)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31608 : (List.range' 31608 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31608 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31608_1681 partners31608_1687)
      (checked_append 1692 5 30 partners31608_1692 partners31608_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31608_1727 partners31608_1753)
      (checked_append 1758 5 2 partners31608_1758 partners31608_1763))))

theorem coverRun31608 : (List.range' 31608 1).all checkCoverage=true :=
  cornerCoverage31608
set_option maxRecDepth 20000 in
theorem coverRun31609 : (List.range' 31609 2).all checkCoverage=true := indexed_coverage_range 31609 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31611_1681 : (List.range' 1681 6).all (neighborCheck 31611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31611_1687 : (List.range' 1687 5).all (neighborCheck 31611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31611_1692 : (List.range' 1692 5).all (neighborCheck 31611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31611_1697 : (List.range' 1697 30).all (neighborCheck 31611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31611_1727 : (List.range' 1727 26).all (neighborCheck 31611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31611_1753 : (List.range' 1753 5).all (neighborCheck 31611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31611_1758 : (List.range' 1758 5).all (neighborCheck 31611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31611_1763 : (List.range' 1763 2).all (neighborCheck 31611)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31611 : (List.range' 31611 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31611 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31611_1681 partners31611_1687)
      (checked_append 1692 5 30 partners31611_1692 partners31611_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31611_1727 partners31611_1753)
      (checked_append 1758 5 2 partners31611_1758 partners31611_1763))))

theorem coverRun31611 : (List.range' 31611 1).all checkCoverage=true :=
  cornerCoverage31611
set_option maxRecDepth 20000 in
theorem coverRun31612 : (List.range' 31612 2).all checkCoverage=true := indexed_coverage_range 31612 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar58_5 (a : Nat) (lo : 31587≤a) (hi : a<31614) : checkCoverage a=true := by
  by_cases s31600 : a<31600
  ·
    by_cases s31593 : a<31593
    ·
      by_cases s31590 : a<31590
      ·
        by_cases s31588 : a<31588
        ·
          exact List.all_eq_true.mp coverRun31587 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31588 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31591 : a<31591
        ·
          exact List.all_eq_true.mp coverRun31590 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31591 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31596 : a<31596
      ·
        by_cases s31594 : a<31594
        ·
          exact List.all_eq_true.mp coverRun31593 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31594 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31597 : a<31597
        ·
          exact List.all_eq_true.mp coverRun31596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31599 : a<31599
          ·
            exact List.all_eq_true.mp coverRun31597 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31599 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31606 : a<31606
    ·
      by_cases s31603 : a<31603
      ·
        by_cases s31602 : a<31602
        ·
          exact List.all_eq_true.mp coverRun31600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31602 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31605 : a<31605
        ·
          exact List.all_eq_true.mp coverRun31603 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31605 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31609 : a<31609
      ·
        by_cases s31608 : a<31608
        ·
          exact List.all_eq_true.mp coverRun31606 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31611 : a<31611
        ·
          exact List.all_eq_true.mp coverRun31609 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31612 : a<31612
          ·
            exact List.all_eq_true.mp coverRun31611 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31612 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
