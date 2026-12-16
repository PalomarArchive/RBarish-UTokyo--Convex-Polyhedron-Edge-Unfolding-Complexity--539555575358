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
theorem coverRun31500 : (List.range' 31500 16).all checkCoverage=true := indexed_coverage_range 31500 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31516 : (List.range' 31516 7).all checkCoverage=true := indexed_coverage_range 31516 7 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31523_1681 : (List.range' 1681 6).all (neighborCheck 31523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31523_1687 : (List.range' 1687 5).all (neighborCheck 31523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31523_1692 : (List.range' 1692 5).all (neighborCheck 31523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31523_1697 : (List.range' 1697 30).all (neighborCheck 31523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31523_1727 : (List.range' 1727 26).all (neighborCheck 31523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31523_1753 : (List.range' 1753 5).all (neighborCheck 31523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31523_1758 : (List.range' 1758 5).all (neighborCheck 31523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31523_1763 : (List.range' 1763 2).all (neighborCheck 31523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31523 : (List.range' 31523 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31523 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31523_1681 partners31523_1687)
      (checked_append 1692 5 30 partners31523_1692 partners31523_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31523_1727 partners31523_1753)
      (checked_append 1758 5 2 partners31523_1758 partners31523_1763))))

theorem coverRun31523 : (List.range' 31523 1).all checkCoverage=true :=
  cornerCoverage31523
set_option maxRecDepth 20000 in
theorem coverRun31524 : (List.range' 31524 1).all checkCoverage=true := indexed_coverage_range 31524 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31525_6570 : (List.range' 6570 5).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6575 : (List.range' 6575 5).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6580 : (List.range' 6580 5).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6585 : (List.range' 6585 5).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6590 : (List.range' 6590 5).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6595 : (List.range' 6595 6).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6601 : (List.range' 6601 10).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6611 : (List.range' 6611 10).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6621 : (List.range' 6621 10).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6631 : (List.range' 6631 10).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6641 : (List.range' 6641 10).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6651 : (List.range' 6651 10).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6661 : (List.range' 6661 10).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6671 : (List.range' 6671 10).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31525_6681 : (List.range' 6681 8).all (neighborCheck 31525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31525 : (List.range' 31525 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31525 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31525_6570
        (checked_append 6575 5 5 partners31525_6575 partners31525_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31525_6585 partners31525_6590)
        (checked_append 6595 6 10 partners31525_6595 partners31525_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31525_6611 partners31525_6621)
        (checked_append 6631 10 10 partners31525_6631 partners31525_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31525_6651 partners31525_6661)
        (checked_append 6671 10 8 partners31525_6671 partners31525_6681)))))

theorem coverRun31525 : (List.range' 31525 1).all checkCoverage=true :=
  cornerCoverage31525
set_option maxRecDepth 20000 in
theorem coverRun31526 : (List.range' 31526 3).all checkCoverage=true := indexed_coverage_range 31526 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31529_1681 : (List.range' 1681 6).all (neighborCheck 31529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31529_1687 : (List.range' 1687 5).all (neighborCheck 31529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31529_1692 : (List.range' 1692 5).all (neighborCheck 31529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31529_1697 : (List.range' 1697 30).all (neighborCheck 31529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31529_1727 : (List.range' 1727 26).all (neighborCheck 31529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31529_1753 : (List.range' 1753 5).all (neighborCheck 31529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31529_1758 : (List.range' 1758 5).all (neighborCheck 31529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31529_1763 : (List.range' 1763 2).all (neighborCheck 31529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31529 : (List.range' 31529 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31529 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31529_1681 partners31529_1687)
      (checked_append 1692 5 30 partners31529_1692 partners31529_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31529_1727 partners31529_1753)
      (checked_append 1758 5 2 partners31529_1758 partners31529_1763))))

theorem coverRun31529 : (List.range' 31529 1).all checkCoverage=true :=
  cornerCoverage31529
set_option maxRecDepth 20000 in
theorem coverRun31530 : (List.range' 31530 16).all checkCoverage=true := indexed_coverage_range 31530 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31546 : (List.range' 31546 2).all checkCoverage=true := indexed_coverage_range 31546 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31548_6570 : (List.range' 6570 5).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6575 : (List.range' 6575 5).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6580 : (List.range' 6580 5).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6585 : (List.range' 6585 5).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6590 : (List.range' 6590 5).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6595 : (List.range' 6595 6).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6601 : (List.range' 6601 10).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6611 : (List.range' 6611 10).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6621 : (List.range' 6621 10).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6631 : (List.range' 6631 10).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6641 : (List.range' 6641 10).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6651 : (List.range' 6651 10).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6661 : (List.range' 6661 10).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6671 : (List.range' 6671 10).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31548_6681 : (List.range' 6681 8).all (neighborCheck 31548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31548 : (List.range' 31548 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31548 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31548_6570
        (checked_append 6575 5 5 partners31548_6575 partners31548_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31548_6585 partners31548_6590)
        (checked_append 6595 6 10 partners31548_6595 partners31548_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31548_6611 partners31548_6621)
        (checked_append 6631 10 10 partners31548_6631 partners31548_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31548_6651 partners31548_6661)
        (checked_append 6671 10 8 partners31548_6671 partners31548_6681)))))

theorem coverRun31548 : (List.range' 31548 1).all checkCoverage=true :=
  cornerCoverage31548
set_option maxRecDepth 20000 in
private theorem partners31549_1681 : (List.range' 1681 6).all (neighborCheck 31549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31549_1687 : (List.range' 1687 5).all (neighborCheck 31549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31549_1692 : (List.range' 1692 5).all (neighborCheck 31549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31549_1697 : (List.range' 1697 30).all (neighborCheck 31549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31549_1727 : (List.range' 1727 26).all (neighborCheck 31549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31549_1753 : (List.range' 1753 5).all (neighborCheck 31549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31549_1758 : (List.range' 1758 5).all (neighborCheck 31549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31549_1763 : (List.range' 1763 2).all (neighborCheck 31549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31549 : (List.range' 31549 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31549 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31549_1681 partners31549_1687)
      (checked_append 1692 5 30 partners31549_1692 partners31549_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31549_1727 partners31549_1753)
      (checked_append 1758 5 2 partners31549_1758 partners31549_1763))))

theorem coverRun31549 : (List.range' 31549 1).all checkCoverage=true :=
  cornerCoverage31549
set_option maxRecDepth 20000 in
theorem coverRun31550 : (List.range' 31550 1).all checkCoverage=true := indexed_coverage_range 31550 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar58_1 (a : Nat) (lo : 31500≤a) (hi : a<31551) : checkCoverage a=true := by
  by_cases s31529 : a<31529
  ·
    by_cases s31524 : a<31524
    ·
      by_cases s31516 : a<31516
      ·
        exact List.all_eq_true.mp coverRun31500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31523 : a<31523
        ·
          exact List.all_eq_true.mp coverRun31516 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31523 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31525 : a<31525
      ·
        exact List.all_eq_true.mp coverRun31524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31526 : a<31526
        ·
          exact List.all_eq_true.mp coverRun31525 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31526 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31548 : a<31548
    ·
      by_cases s31530 : a<31530
      ·
        exact List.all_eq_true.mp coverRun31529 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31546 : a<31546
        ·
          exact List.all_eq_true.mp coverRun31530 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31546 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31549 : a<31549
      ·
        exact List.all_eq_true.mp coverRun31548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31550 : a<31550
        ·
          exact List.all_eq_true.mp coverRun31549 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
