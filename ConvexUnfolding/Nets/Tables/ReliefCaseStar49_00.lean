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
theorem coverRun26460 : (List.range' 26460 16).all checkCoverage=true := indexed_coverage_range 26460 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26476 : (List.range' 26476 16).all checkCoverage=true := indexed_coverage_range 26476 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26492 : (List.range' 26492 16).all checkCoverage=true := indexed_coverage_range 26492 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26508 : (List.range' 26508 16).all checkCoverage=true := indexed_coverage_range 26508 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26524 : (List.range' 26524 16).all checkCoverage=true := indexed_coverage_range 26524 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26540 : (List.range' 26540 6).all checkCoverage=true := indexed_coverage_range 26540 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26546_6570 : (List.range' 6570 5).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6575 : (List.range' 6575 5).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6580 : (List.range' 6580 5).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6585 : (List.range' 6585 5).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6590 : (List.range' 6590 5).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6595 : (List.range' 6595 7).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6602 : (List.range' 6602 10).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6612 : (List.range' 6612 10).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6622 : (List.range' 6622 10).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6632 : (List.range' 6632 10).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6642 : (List.range' 6642 10).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6652 : (List.range' 6652 10).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6662 : (List.range' 6662 10).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6672 : (List.range' 6672 10).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26546_6682 : (List.range' 6682 7).all (neighborCheck 26546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26546 : (List.range' 26546 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26546 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26546_6570
        (checked_append 6575 5 5 partners26546_6575 partners26546_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26546_6585 partners26546_6590)
        (checked_append 6595 7 10 partners26546_6595 partners26546_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26546_6612 partners26546_6622)
        (checked_append 6632 10 10 partners26546_6632 partners26546_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26546_6652 partners26546_6662)
        (checked_append 6672 10 7 partners26546_6672 partners26546_6682)))))

theorem coverRun26546 : (List.range' 26546 1).all checkCoverage=true :=
  cornerCoverage26546
set_option maxRecDepth 20000 in
theorem coverRun26547 : (List.range' 26547 1).all checkCoverage=true := indexed_coverage_range 26547 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26548_1681 : (List.range' 1681 23).all (neighborCheck 26548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26548_1704 : (List.range' 1704 5).all (neighborCheck 26548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26548_1709 : (List.range' 1709 5).all (neighborCheck 26548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26548_1714 : (List.range' 1714 5).all (neighborCheck 26548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26548_1719 : (List.range' 1719 5).all (neighborCheck 26548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26548_1724 : (List.range' 1724 5).all (neighborCheck 26548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26548_1729 : (List.range' 1729 5).all (neighborCheck 26548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26548_1734 : (List.range' 1734 5).all (neighborCheck 26548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26548_1739 : (List.range' 1739 5).all (neighborCheck 26548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26548_1744 : (List.range' 1744 21).all (neighborCheck 26548)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26548 : (List.range' 26548 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26548 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26548_1681 partners26548_1704)
      (checked_append 1709 5 10
        partners26548_1709
        (checked_append 1714 5 5 partners26548_1714 partners26548_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26548_1724 partners26548_1729)
      (checked_append 1734 5 26
        partners26548_1734
        (checked_append 1739 5 21 partners26548_1739 partners26548_1744)))))

theorem coverRun26548 : (List.range' 26548 1).all checkCoverage=true :=
  cornerCoverage26548
set_option maxRecDepth 20000 in
theorem coverRun26549 : (List.range' 26549 16).all checkCoverage=true := indexed_coverage_range 26549 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26565 : (List.range' 26565 3).all checkCoverage=true := indexed_coverage_range 26565 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26568_6570 : (List.range' 6570 5).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6575 : (List.range' 6575 5).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6580 : (List.range' 6580 5).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6585 : (List.range' 6585 5).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6590 : (List.range' 6590 5).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6595 : (List.range' 6595 7).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6602 : (List.range' 6602 10).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6612 : (List.range' 6612 10).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6622 : (List.range' 6622 10).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6632 : (List.range' 6632 10).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6642 : (List.range' 6642 10).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6652 : (List.range' 6652 10).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6662 : (List.range' 6662 10).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6672 : (List.range' 6672 10).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26568_6682 : (List.range' 6682 7).all (neighborCheck 26568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26568 : (List.range' 26568 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26568 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26568_6570
        (checked_append 6575 5 5 partners26568_6575 partners26568_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26568_6585 partners26568_6590)
        (checked_append 6595 7 10 partners26568_6595 partners26568_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26568_6612 partners26568_6622)
        (checked_append 6632 10 10 partners26568_6632 partners26568_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26568_6652 partners26568_6662)
        (checked_append 6672 10 7 partners26568_6672 partners26568_6682)))))

theorem coverRun26568 : (List.range' 26568 1).all checkCoverage=true :=
  cornerCoverage26568
set_option maxRecDepth 20000 in
theorem coverRun26569 : (List.range' 26569 1).all checkCoverage=true := indexed_coverage_range 26569 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26570_1681 : (List.range' 1681 23).all (neighborCheck 26570)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26570_1704 : (List.range' 1704 5).all (neighborCheck 26570)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26570_1709 : (List.range' 1709 5).all (neighborCheck 26570)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26570_1714 : (List.range' 1714 5).all (neighborCheck 26570)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26570_1719 : (List.range' 1719 5).all (neighborCheck 26570)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26570_1724 : (List.range' 1724 5).all (neighborCheck 26570)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26570_1729 : (List.range' 1729 5).all (neighborCheck 26570)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26570_1734 : (List.range' 1734 5).all (neighborCheck 26570)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26570_1739 : (List.range' 1739 5).all (neighborCheck 26570)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26570_1744 : (List.range' 1744 21).all (neighborCheck 26570)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26570 : (List.range' 26570 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26570 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 43 41
    (checked_append 1681 28 15
      (checked_append 1681 23 5 partners26570_1681 partners26570_1704)
      (checked_append 1709 5 10
        partners26570_1709
        (checked_append 1714 5 5 partners26570_1714 partners26570_1719)))
    (checked_append 1724 10 31
      (checked_append 1724 5 5 partners26570_1724 partners26570_1729)
      (checked_append 1734 5 26
        partners26570_1734
        (checked_append 1739 5 21 partners26570_1739 partners26570_1744)))))

theorem coverRun26570 : (List.range' 26570 1).all checkCoverage=true :=
  cornerCoverage26570
theorem coverageStar49_0 (a : Nat) (lo : 26460≤a) (hi : a<26571) : checkCoverage a=true := by
  by_cases s26547 : a<26547
  ·
    by_cases s26508 : a<26508
    ·
      by_cases s26476 : a<26476
      ·
        exact List.all_eq_true.mp coverRun26460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26492 : a<26492
        ·
          exact List.all_eq_true.mp coverRun26476 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26492 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26540 : a<26540
      ·
        by_cases s26524 : a<26524
        ·
          exact List.all_eq_true.mp coverRun26508 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26524 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26546 : a<26546
        ·
          exact List.all_eq_true.mp coverRun26540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26546 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26565 : a<26565
    ·
      by_cases s26548 : a<26548
      ·
        exact List.all_eq_true.mp coverRun26547 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26549 : a<26549
        ·
          exact List.all_eq_true.mp coverRun26548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26549 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26569 : a<26569
      ·
        by_cases s26568 : a<26568
        ·
          exact List.all_eq_true.mp coverRun26565 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26568 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26570 : a<26570
        ·
          exact List.all_eq_true.mp coverRun26569 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26570 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
