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
private theorem partners30717_1681 : (List.range' 1681 6).all (neighborCheck 30717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30717_1687 : (List.range' 1687 5).all (neighborCheck 30717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30717_1692 : (List.range' 1692 5).all (neighborCheck 30717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30717_1697 : (List.range' 1697 30).all (neighborCheck 30717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30717_1727 : (List.range' 1727 26).all (neighborCheck 30717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30717_1753 : (List.range' 1753 5).all (neighborCheck 30717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30717_1758 : (List.range' 1758 5).all (neighborCheck 30717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30717_1763 : (List.range' 1763 2).all (neighborCheck 30717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30717 : (List.range' 30717 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30717 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30717_1681 partners30717_1687)
      (checked_append 1692 5 30 partners30717_1692 partners30717_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30717_1727 partners30717_1753)
      (checked_append 1758 5 2 partners30717_1758 partners30717_1763))))

theorem coverRun30717 : (List.range' 30717 1).all checkCoverage=true :=
  cornerCoverage30717
set_option maxRecDepth 20000 in
theorem coverRun30718 : (List.range' 30718 2).all checkCoverage=true := indexed_coverage_range 30718 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30720_1681 : (List.range' 1681 6).all (neighborCheck 30720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30720_1687 : (List.range' 1687 5).all (neighborCheck 30720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30720_1692 : (List.range' 1692 5).all (neighborCheck 30720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30720_1697 : (List.range' 1697 30).all (neighborCheck 30720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30720_1727 : (List.range' 1727 26).all (neighborCheck 30720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30720_1753 : (List.range' 1753 5).all (neighborCheck 30720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30720_1758 : (List.range' 1758 5).all (neighborCheck 30720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30720_1763 : (List.range' 1763 2).all (neighborCheck 30720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30720 : (List.range' 30720 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30720 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30720_1681 partners30720_1687)
      (checked_append 1692 5 30 partners30720_1692 partners30720_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30720_1727 partners30720_1753)
      (checked_append 1758 5 2 partners30720_1758 partners30720_1763))))

theorem coverRun30720 : (List.range' 30720 1).all checkCoverage=true :=
  cornerCoverage30720
set_option maxRecDepth 20000 in
theorem coverRun30721 : (List.range' 30721 4).all checkCoverage=true := indexed_coverage_range 30721 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30725_6570 : (List.range' 6570 5).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6575 : (List.range' 6575 5).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6580 : (List.range' 6580 5).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6585 : (List.range' 6585 5).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6590 : (List.range' 6590 5).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6595 : (List.range' 6595 6).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6601 : (List.range' 6601 10).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6611 : (List.range' 6611 10).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6621 : (List.range' 6621 10).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6631 : (List.range' 6631 10).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6641 : (List.range' 6641 10).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6651 : (List.range' 6651 10).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6661 : (List.range' 6661 10).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6671 : (List.range' 6671 10).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30725_6681 : (List.range' 6681 8).all (neighborCheck 30725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30725 : (List.range' 30725 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30725 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30725_6570
        (checked_append 6575 5 5 partners30725_6575 partners30725_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30725_6585 partners30725_6590)
        (checked_append 6595 6 10 partners30725_6595 partners30725_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30725_6611 partners30725_6621)
        (checked_append 6631 10 10 partners30725_6631 partners30725_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30725_6651 partners30725_6661)
        (checked_append 6671 10 8 partners30725_6671 partners30725_6681)))))

theorem coverRun30725 : (List.range' 30725 1).all checkCoverage=true :=
  cornerCoverage30725
set_option maxRecDepth 20000 in
theorem coverRun30726 : (List.range' 30726 16).all checkCoverage=true := indexed_coverage_range 30726 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30742 : (List.range' 30742 16).all checkCoverage=true := indexed_coverage_range 30742 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30758 : (List.range' 30758 4).all checkCoverage=true := indexed_coverage_range 30758 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30762_6570 : (List.range' 6570 5).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6575 : (List.range' 6575 5).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6580 : (List.range' 6580 5).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6585 : (List.range' 6585 5).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6590 : (List.range' 6590 5).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6595 : (List.range' 6595 6).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6601 : (List.range' 6601 10).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6611 : (List.range' 6611 10).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6621 : (List.range' 6621 10).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6631 : (List.range' 6631 10).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6641 : (List.range' 6641 10).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6651 : (List.range' 6651 10).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6661 : (List.range' 6661 10).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6671 : (List.range' 6671 10).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30762_6681 : (List.range' 6681 8).all (neighborCheck 30762)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30762 : (List.range' 30762 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30762 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30762_6570
        (checked_append 6575 5 5 partners30762_6575 partners30762_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30762_6585 partners30762_6590)
        (checked_append 6595 6 10 partners30762_6595 partners30762_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30762_6611 partners30762_6621)
        (checked_append 6631 10 10 partners30762_6631 partners30762_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30762_6651 partners30762_6661)
        (checked_append 6671 10 8 partners30762_6671 partners30762_6681)))))

theorem coverRun30762 : (List.range' 30762 1).all checkCoverage=true :=
  cornerCoverage30762
set_option maxRecDepth 20000 in
theorem coverRun30763 : (List.range' 30763 2).all checkCoverage=true := indexed_coverage_range 30763 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30765_6570 : (List.range' 6570 5).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6575 : (List.range' 6575 5).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6580 : (List.range' 6580 5).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6585 : (List.range' 6585 5).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6590 : (List.range' 6590 5).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6595 : (List.range' 6595 6).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6601 : (List.range' 6601 10).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6611 : (List.range' 6611 10).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6621 : (List.range' 6621 10).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6631 : (List.range' 6631 10).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6641 : (List.range' 6641 10).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6651 : (List.range' 6651 10).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6661 : (List.range' 6661 10).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6671 : (List.range' 6671 10).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30765_6681 : (List.range' 6681 8).all (neighborCheck 30765)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30765 : (List.range' 30765 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30765 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30765_6570
        (checked_append 6575 5 5 partners30765_6575 partners30765_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30765_6585 partners30765_6590)
        (checked_append 6595 6 10 partners30765_6595 partners30765_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30765_6611 partners30765_6621)
        (checked_append 6631 10 10 partners30765_6631 partners30765_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30765_6651 partners30765_6661)
        (checked_append 6671 10 8 partners30765_6671 partners30765_6681)))))

theorem coverRun30765 : (List.range' 30765 1).all checkCoverage=true :=
  cornerCoverage30765
set_option maxRecDepth 20000 in
theorem coverRun30766 : (List.range' 30766 2).all checkCoverage=true := indexed_coverage_range 30766 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar56_4 (a : Nat) (lo : 30717≤a) (hi : a<30768) : checkCoverage a=true := by
  by_cases s30742 : a<30742
  ·
    by_cases s30721 : a<30721
    ·
      by_cases s30718 : a<30718
      ·
        exact List.all_eq_true.mp coverRun30717 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30720 : a<30720
        ·
          exact List.all_eq_true.mp coverRun30718 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30725 : a<30725
      ·
        exact List.all_eq_true.mp coverRun30721 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30726 : a<30726
        ·
          exact List.all_eq_true.mp coverRun30725 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30726 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30763 : a<30763
    ·
      by_cases s30758 : a<30758
      ·
        exact List.all_eq_true.mp coverRun30742 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30762 : a<30762
        ·
          exact List.all_eq_true.mp coverRun30758 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30762 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30765 : a<30765
      ·
        exact List.all_eq_true.mp coverRun30763 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30766 : a<30766
        ·
          exact List.all_eq_true.mp coverRun30765 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30766 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
