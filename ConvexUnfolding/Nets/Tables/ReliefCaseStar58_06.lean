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
private theorem partners31614_1681 : (List.range' 1681 6).all (neighborCheck 31614)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31614_1687 : (List.range' 1687 5).all (neighborCheck 31614)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31614_1692 : (List.range' 1692 5).all (neighborCheck 31614)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31614_1697 : (List.range' 1697 30).all (neighborCheck 31614)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31614_1727 : (List.range' 1727 26).all (neighborCheck 31614)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31614_1753 : (List.range' 1753 5).all (neighborCheck 31614)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31614_1758 : (List.range' 1758 5).all (neighborCheck 31614)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31614_1763 : (List.range' 1763 2).all (neighborCheck 31614)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31614 : (List.range' 31614 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31614 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31614_1681 partners31614_1687)
      (checked_append 1692 5 30 partners31614_1692 partners31614_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31614_1727 partners31614_1753)
      (checked_append 1758 5 2 partners31614_1758 partners31614_1763))))

theorem coverRun31614 : (List.range' 31614 1).all checkCoverage=true :=
  cornerCoverage31614
set_option maxRecDepth 20000 in
theorem coverRun31615 : (List.range' 31615 2).all checkCoverage=true := indexed_coverage_range 31615 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31617_1681 : (List.range' 1681 6).all (neighborCheck 31617)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31617_1687 : (List.range' 1687 5).all (neighborCheck 31617)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31617_1692 : (List.range' 1692 5).all (neighborCheck 31617)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31617_1697 : (List.range' 1697 30).all (neighborCheck 31617)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31617_1727 : (List.range' 1727 26).all (neighborCheck 31617)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31617_1753 : (List.range' 1753 5).all (neighborCheck 31617)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31617_1758 : (List.range' 1758 5).all (neighborCheck 31617)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31617_1763 : (List.range' 1763 2).all (neighborCheck 31617)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31617 : (List.range' 31617 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31617 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31617_1681 partners31617_1687)
      (checked_append 1692 5 30 partners31617_1692 partners31617_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31617_1727 partners31617_1753)
      (checked_append 1758 5 2 partners31617_1758 partners31617_1763))))

theorem coverRun31617 : (List.range' 31617 1).all checkCoverage=true :=
  cornerCoverage31617
set_option maxRecDepth 20000 in
theorem coverRun31618 : (List.range' 31618 2).all checkCoverage=true := indexed_coverage_range 31618 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31620_1681 : (List.range' 1681 6).all (neighborCheck 31620)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31620_1687 : (List.range' 1687 5).all (neighborCheck 31620)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31620_1692 : (List.range' 1692 5).all (neighborCheck 31620)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31620_1697 : (List.range' 1697 30).all (neighborCheck 31620)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31620_1727 : (List.range' 1727 26).all (neighborCheck 31620)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31620_1753 : (List.range' 1753 5).all (neighborCheck 31620)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31620_1758 : (List.range' 1758 5).all (neighborCheck 31620)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31620_1763 : (List.range' 1763 2).all (neighborCheck 31620)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31620 : (List.range' 31620 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31620 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31620_1681 partners31620_1687)
      (checked_append 1692 5 30 partners31620_1692 partners31620_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31620_1727 partners31620_1753)
      (checked_append 1758 5 2 partners31620_1758 partners31620_1763))))

theorem coverRun31620 : (List.range' 31620 1).all checkCoverage=true :=
  cornerCoverage31620
set_option maxRecDepth 20000 in
theorem coverRun31621 : (List.range' 31621 2).all checkCoverage=true := indexed_coverage_range 31621 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31623_1681 : (List.range' 1681 6).all (neighborCheck 31623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31623_1687 : (List.range' 1687 5).all (neighborCheck 31623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31623_1692 : (List.range' 1692 5).all (neighborCheck 31623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31623_1697 : (List.range' 1697 30).all (neighborCheck 31623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31623_1727 : (List.range' 1727 26).all (neighborCheck 31623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31623_1753 : (List.range' 1753 5).all (neighborCheck 31623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31623_1758 : (List.range' 1758 5).all (neighborCheck 31623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31623_1763 : (List.range' 1763 2).all (neighborCheck 31623)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31623 : (List.range' 31623 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31623 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31623_1681 partners31623_1687)
      (checked_append 1692 5 30 partners31623_1692 partners31623_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31623_1727 partners31623_1753)
      (checked_append 1758 5 2 partners31623_1758 partners31623_1763))))

theorem coverRun31623 : (List.range' 31623 1).all checkCoverage=true :=
  cornerCoverage31623
set_option maxRecDepth 20000 in
theorem coverRun31624 : (List.range' 31624 2).all checkCoverage=true := indexed_coverage_range 31624 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31626_1681 : (List.range' 1681 6).all (neighborCheck 31626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31626_1687 : (List.range' 1687 5).all (neighborCheck 31626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31626_1692 : (List.range' 1692 5).all (neighborCheck 31626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31626_1697 : (List.range' 1697 30).all (neighborCheck 31626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31626_1727 : (List.range' 1727 26).all (neighborCheck 31626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31626_1753 : (List.range' 1753 5).all (neighborCheck 31626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31626_1758 : (List.range' 1758 5).all (neighborCheck 31626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31626_1763 : (List.range' 1763 2).all (neighborCheck 31626)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31626 : (List.range' 31626 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31626 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31626_1681 partners31626_1687)
      (checked_append 1692 5 30 partners31626_1692 partners31626_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31626_1727 partners31626_1753)
      (checked_append 1758 5 2 partners31626_1758 partners31626_1763))))

theorem coverRun31626 : (List.range' 31626 1).all checkCoverage=true :=
  cornerCoverage31626
set_option maxRecDepth 20000 in
theorem coverRun31627 : (List.range' 31627 2).all checkCoverage=true := indexed_coverage_range 31627 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31629_1681 : (List.range' 1681 6).all (neighborCheck 31629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31629_1687 : (List.range' 1687 5).all (neighborCheck 31629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31629_1692 : (List.range' 1692 5).all (neighborCheck 31629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31629_1697 : (List.range' 1697 30).all (neighborCheck 31629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31629_1727 : (List.range' 1727 26).all (neighborCheck 31629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31629_1753 : (List.range' 1753 5).all (neighborCheck 31629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31629_1758 : (List.range' 1758 5).all (neighborCheck 31629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31629_1763 : (List.range' 1763 2).all (neighborCheck 31629)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31629 : (List.range' 31629 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31629 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners31629_1681 partners31629_1687)
      (checked_append 1692 5 30 partners31629_1692 partners31629_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners31629_1727 partners31629_1753)
      (checked_append 1758 5 2 partners31629_1758 partners31629_1763))))

theorem coverRun31629 : (List.range' 31629 1).all checkCoverage=true :=
  cornerCoverage31629
set_option maxRecDepth 20000 in
theorem coverRun31630 : (List.range' 31630 16).all checkCoverage=true := indexed_coverage_range 31630 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31646 : (List.range' 31646 16).all checkCoverage=true := indexed_coverage_range 31646 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31662 : (List.range' 31662 16).all checkCoverage=true := indexed_coverage_range 31662 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31678 : (List.range' 31678 16).all checkCoverage=true := indexed_coverage_range 31678 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31694 : (List.range' 31694 16).all checkCoverage=true := indexed_coverage_range 31694 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31710 : (List.range' 31710 16).all checkCoverage=true := indexed_coverage_range 31710 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31726 : (List.range' 31726 16).all checkCoverage=true := indexed_coverage_range 31726 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31742 : (List.range' 31742 16).all checkCoverage=true := indexed_coverage_range 31742 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31758 : (List.range' 31758 16).all checkCoverage=true := indexed_coverage_range 31758 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31774 : (List.range' 31774 16).all checkCoverage=true := indexed_coverage_range 31774 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31790 : (List.range' 31790 4).all checkCoverage=true := indexed_coverage_range 31790 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar58_6 (a : Nat) (lo : 31614≤a) (hi : a<31794) : checkCoverage a=true := by
  by_cases s31630 : a<31630
  ·
    by_cases s31621 : a<31621
    ·
      by_cases s31617 : a<31617
      ·
        by_cases s31615 : a<31615
        ·
          exact List.all_eq_true.mp coverRun31614 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31615 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31618 : a<31618
        ·
          exact List.all_eq_true.mp coverRun31617 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31620 : a<31620
          ·
            exact List.all_eq_true.mp coverRun31618 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31626 : a<31626
      ·
        by_cases s31623 : a<31623
        ·
          exact List.all_eq_true.mp coverRun31621 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31624 : a<31624
          ·
            exact List.all_eq_true.mp coverRun31623 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31627 : a<31627
        ·
          exact List.all_eq_true.mp coverRun31626 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31629 : a<31629
          ·
            exact List.all_eq_true.mp coverRun31627 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31629 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31710 : a<31710
    ·
      by_cases s31662 : a<31662
      ·
        by_cases s31646 : a<31646
        ·
          exact List.all_eq_true.mp coverRun31630 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31646 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31678 : a<31678
        ·
          exact List.all_eq_true.mp coverRun31662 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31694 : a<31694
          ·
            exact List.all_eq_true.mp coverRun31678 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31694 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31758 : a<31758
      ·
        by_cases s31726 : a<31726
        ·
          exact List.all_eq_true.mp coverRun31710 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31742 : a<31742
          ·
            exact List.all_eq_true.mp coverRun31726 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31742 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31774 : a<31774
        ·
          exact List.all_eq_true.mp coverRun31758 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31790 : a<31790
          ·
            exact List.all_eq_true.mp coverRun31774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun31790 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
