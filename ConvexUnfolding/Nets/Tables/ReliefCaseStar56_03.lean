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
theorem coverRun30696 : (List.range' 30696 3).all checkCoverage=true := indexed_coverage_range 30696 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30699_1681 : (List.range' 1681 6).all (neighborCheck 30699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30699_1687 : (List.range' 1687 5).all (neighborCheck 30699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30699_1692 : (List.range' 1692 5).all (neighborCheck 30699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30699_1697 : (List.range' 1697 30).all (neighborCheck 30699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30699_1727 : (List.range' 1727 26).all (neighborCheck 30699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30699_1753 : (List.range' 1753 5).all (neighborCheck 30699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30699_1758 : (List.range' 1758 5).all (neighborCheck 30699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30699_1763 : (List.range' 1763 2).all (neighborCheck 30699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30699 : (List.range' 30699 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30699 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30699_1681 partners30699_1687)
      (checked_append 1692 5 30 partners30699_1692 partners30699_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30699_1727 partners30699_1753)
      (checked_append 1758 5 2 partners30699_1758 partners30699_1763))))

theorem coverRun30699 : (List.range' 30699 1).all checkCoverage=true :=
  cornerCoverage30699
set_option maxRecDepth 20000 in
theorem coverRun30700 : (List.range' 30700 2).all checkCoverage=true := indexed_coverage_range 30700 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30702_1681 : (List.range' 1681 6).all (neighborCheck 30702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30702_1687 : (List.range' 1687 5).all (neighborCheck 30702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30702_1692 : (List.range' 1692 5).all (neighborCheck 30702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30702_1697 : (List.range' 1697 30).all (neighborCheck 30702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30702_1727 : (List.range' 1727 26).all (neighborCheck 30702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30702_1753 : (List.range' 1753 5).all (neighborCheck 30702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30702_1758 : (List.range' 1758 5).all (neighborCheck 30702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30702_1763 : (List.range' 1763 2).all (neighborCheck 30702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30702 : (List.range' 30702 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30702 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30702_1681 partners30702_1687)
      (checked_append 1692 5 30 partners30702_1692 partners30702_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30702_1727 partners30702_1753)
      (checked_append 1758 5 2 partners30702_1758 partners30702_1763))))

theorem coverRun30702 : (List.range' 30702 1).all checkCoverage=true :=
  cornerCoverage30702
set_option maxRecDepth 20000 in
private theorem partners30703_6570 : (List.range' 6570 5).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6575 : (List.range' 6575 5).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6580 : (List.range' 6580 5).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6585 : (List.range' 6585 5).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6590 : (List.range' 6590 5).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6595 : (List.range' 6595 6).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6601 : (List.range' 6601 10).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6611 : (List.range' 6611 10).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6621 : (List.range' 6621 10).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6631 : (List.range' 6631 10).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6641 : (List.range' 6641 10).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6651 : (List.range' 6651 10).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6661 : (List.range' 6661 10).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6671 : (List.range' 6671 10).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30703_6681 : (List.range' 6681 8).all (neighborCheck 30703)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30703 : (List.range' 30703 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30703 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30703_6570
        (checked_append 6575 5 5 partners30703_6575 partners30703_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30703_6585 partners30703_6590)
        (checked_append 6595 6 10 partners30703_6595 partners30703_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30703_6611 partners30703_6621)
        (checked_append 6631 10 10 partners30703_6631 partners30703_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30703_6651 partners30703_6661)
        (checked_append 6671 10 8 partners30703_6671 partners30703_6681)))))

theorem coverRun30703 : (List.range' 30703 1).all checkCoverage=true :=
  cornerCoverage30703
set_option maxRecDepth 20000 in
theorem coverRun30704 : (List.range' 30704 1).all checkCoverage=true := indexed_coverage_range 30704 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30705_1681 : (List.range' 1681 6).all (neighborCheck 30705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30705_1687 : (List.range' 1687 5).all (neighborCheck 30705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30705_1692 : (List.range' 1692 5).all (neighborCheck 30705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30705_1697 : (List.range' 1697 30).all (neighborCheck 30705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30705_1727 : (List.range' 1727 26).all (neighborCheck 30705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30705_1753 : (List.range' 1753 5).all (neighborCheck 30705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30705_1758 : (List.range' 1758 5).all (neighborCheck 30705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30705_1763 : (List.range' 1763 2).all (neighborCheck 30705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30705 : (List.range' 30705 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30705 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30705_1681 partners30705_1687)
      (checked_append 1692 5 30 partners30705_1692 partners30705_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30705_1727 partners30705_1753)
      (checked_append 1758 5 2 partners30705_1758 partners30705_1763))))

theorem coverRun30705 : (List.range' 30705 1).all checkCoverage=true :=
  cornerCoverage30705
set_option maxRecDepth 20000 in
theorem coverRun30706 : (List.range' 30706 2).all checkCoverage=true := indexed_coverage_range 30706 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30708_1681 : (List.range' 1681 6).all (neighborCheck 30708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30708_1687 : (List.range' 1687 5).all (neighborCheck 30708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30708_1692 : (List.range' 1692 5).all (neighborCheck 30708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30708_1697 : (List.range' 1697 30).all (neighborCheck 30708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30708_1727 : (List.range' 1727 26).all (neighborCheck 30708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30708_1753 : (List.range' 1753 5).all (neighborCheck 30708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30708_1758 : (List.range' 1758 5).all (neighborCheck 30708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30708_1763 : (List.range' 1763 2).all (neighborCheck 30708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30708 : (List.range' 30708 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30708 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30708_1681 partners30708_1687)
      (checked_append 1692 5 30 partners30708_1692 partners30708_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30708_1727 partners30708_1753)
      (checked_append 1758 5 2 partners30708_1758 partners30708_1763))))

theorem coverRun30708 : (List.range' 30708 1).all checkCoverage=true :=
  cornerCoverage30708
set_option maxRecDepth 20000 in
theorem coverRun30709 : (List.range' 30709 2).all checkCoverage=true := indexed_coverage_range 30709 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30711_1681 : (List.range' 1681 6).all (neighborCheck 30711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30711_1687 : (List.range' 1687 5).all (neighborCheck 30711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30711_1692 : (List.range' 1692 5).all (neighborCheck 30711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30711_1697 : (List.range' 1697 30).all (neighborCheck 30711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30711_1727 : (List.range' 1727 26).all (neighborCheck 30711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30711_1753 : (List.range' 1753 5).all (neighborCheck 30711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30711_1758 : (List.range' 1758 5).all (neighborCheck 30711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30711_1763 : (List.range' 1763 2).all (neighborCheck 30711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30711 : (List.range' 30711 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30711 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30711_1681 partners30711_1687)
      (checked_append 1692 5 30 partners30711_1692 partners30711_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30711_1727 partners30711_1753)
      (checked_append 1758 5 2 partners30711_1758 partners30711_1763))))

theorem coverRun30711 : (List.range' 30711 1).all checkCoverage=true :=
  cornerCoverage30711
set_option maxRecDepth 20000 in
theorem coverRun30712 : (List.range' 30712 2).all checkCoverage=true := indexed_coverage_range 30712 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30714_1681 : (List.range' 1681 6).all (neighborCheck 30714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30714_1687 : (List.range' 1687 5).all (neighborCheck 30714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30714_1692 : (List.range' 1692 5).all (neighborCheck 30714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30714_1697 : (List.range' 1697 30).all (neighborCheck 30714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30714_1727 : (List.range' 1727 26).all (neighborCheck 30714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30714_1753 : (List.range' 1753 5).all (neighborCheck 30714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30714_1758 : (List.range' 1758 5).all (neighborCheck 30714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30714_1763 : (List.range' 1763 2).all (neighborCheck 30714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30714 : (List.range' 30714 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30714 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners30714_1681 partners30714_1687)
      (checked_append 1692 5 30 partners30714_1692 partners30714_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners30714_1727 partners30714_1753)
      (checked_append 1758 5 2 partners30714_1758 partners30714_1763))))

theorem coverRun30714 : (List.range' 30714 1).all checkCoverage=true :=
  cornerCoverage30714
set_option maxRecDepth 20000 in
theorem coverRun30715 : (List.range' 30715 2).all checkCoverage=true := indexed_coverage_range 30715 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar56_3 (a : Nat) (lo : 30696≤a) (hi : a<30717) : checkCoverage a=true := by
  by_cases s30706 : a<30706
  ·
    by_cases s30702 : a<30702
    ·
      by_cases s30699 : a<30699
      ·
        exact List.all_eq_true.mp coverRun30696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30700 : a<30700
        ·
          exact List.all_eq_true.mp coverRun30699 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30704 : a<30704
      ·
        by_cases s30703 : a<30703
        ·
          exact List.all_eq_true.mp coverRun30702 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30703 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30705 : a<30705
        ·
          exact List.all_eq_true.mp coverRun30704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30705 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30711 : a<30711
    ·
      by_cases s30708 : a<30708
      ·
        exact List.all_eq_true.mp coverRun30706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30709 : a<30709
        ·
          exact List.all_eq_true.mp coverRun30708 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30709 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30714 : a<30714
      ·
        by_cases s30712 : a<30712
        ·
          exact List.all_eq_true.mp coverRun30711 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30715 : a<30715
        ·
          exact List.all_eq_true.mp coverRun30714 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30715 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
