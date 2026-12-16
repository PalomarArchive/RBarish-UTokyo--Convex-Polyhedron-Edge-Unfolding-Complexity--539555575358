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
private theorem partners32667_11637 : (List.range' 11637 5).all (neighborCheck 32667)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32667_11642 : (List.range' 11642 6).all (neighborCheck 32667)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32667_11648 : (List.range' 11648 5).all (neighborCheck 32667)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32667_11653 : (List.range' 11653 2).all (neighborCheck 32667)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32667 : (List.range' 32667 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32667 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 5 6 partners32667_11637 partners32667_11642)
    (checked_append 11648 5 2 partners32667_11648 partners32667_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32668 : (List.range' 32668 2).all checkCoverage=true := indexed_coverage_range 32668 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32667 : (List.range' 32667 3).all checkCoverage=true :=
  (checked_append 32667 1 2 cornerCoverage32667 cornerBlock32668)
set_option maxRecDepth 20000 in
private theorem partners32670_11637 : (List.range' 11637 5).all (neighborCheck 32670)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32670_11642 : (List.range' 11642 6).all (neighborCheck 32670)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32670_11648 : (List.range' 11648 5).all (neighborCheck 32670)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32670_11653 : (List.range' 11653 2).all (neighborCheck 32670)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32670 : (List.range' 32670 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32670 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 5 6 partners32670_11637 partners32670_11642)
    (checked_append 11648 5 2 partners32670_11648 partners32670_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32671 : (List.range' 32671 2).all checkCoverage=true := indexed_coverage_range 32671 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32670 : (List.range' 32670 3).all checkCoverage=true :=
  (checked_append 32670 1 2 cornerCoverage32670 cornerBlock32671)
set_option maxRecDepth 20000 in
private theorem partners32673_11637 : (List.range' 11637 5).all (neighborCheck 32673)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32673_11642 : (List.range' 11642 6).all (neighborCheck 32673)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32673_11648 : (List.range' 11648 5).all (neighborCheck 32673)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32673_11653 : (List.range' 11653 2).all (neighborCheck 32673)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32673 : (List.range' 32673 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32673 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 5 6 partners32673_11637 partners32673_11642)
    (checked_append 11648 5 2 partners32673_11648 partners32673_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32674 : (List.range' 32674 2).all checkCoverage=true := indexed_coverage_range 32674 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32673 : (List.range' 32673 3).all checkCoverage=true :=
  (checked_append 32673 1 2 cornerCoverage32673 cornerBlock32674)
set_option maxRecDepth 20000 in
private theorem partners32676_11637 : (List.range' 11637 5).all (neighborCheck 32676)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32676_11642 : (List.range' 11642 5).all (neighborCheck 32676)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32676_11647 : (List.range' 11647 6).all (neighborCheck 32676)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32676_11653 : (List.range' 11653 2).all (neighborCheck 32676)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32676 : (List.range' 32676 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32676 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 10 8
    (checked_append 11637 5 5 partners32676_11637 partners32676_11642)
    (checked_append 11647 6 2 partners32676_11647 partners32676_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32677 : (List.range' 32677 2).all checkCoverage=true := indexed_coverage_range 32677 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32676 : (List.range' 32676 3).all checkCoverage=true :=
  (checked_append 32676 1 2 cornerCoverage32676 cornerBlock32677)
set_option maxRecDepth 20000 in
private theorem partners32679_11637 : (List.range' 11637 5).all (neighborCheck 32679)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32679_11642 : (List.range' 11642 5).all (neighborCheck 32679)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32679_11647 : (List.range' 11647 6).all (neighborCheck 32679)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32679_11653 : (List.range' 11653 2).all (neighborCheck 32679)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32679 : (List.range' 32679 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32679 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 10 8
    (checked_append 11637 5 5 partners32679_11637 partners32679_11642)
    (checked_append 11647 6 2 partners32679_11647 partners32679_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32680 : (List.range' 32680 2).all checkCoverage=true := indexed_coverage_range 32680 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32679 : (List.range' 32679 3).all checkCoverage=true :=
  (checked_append 32679 1 2 cornerCoverage32679 cornerBlock32680)
set_option maxRecDepth 20000 in
private theorem partners32682_11637 : (List.range' 11637 5).all (neighborCheck 32682)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32682_11642 : (List.range' 11642 5).all (neighborCheck 32682)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32682_11647 : (List.range' 11647 6).all (neighborCheck 32682)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32682_11653 : (List.range' 11653 2).all (neighborCheck 32682)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32682 : (List.range' 32682 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32682 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 10 8
    (checked_append 11637 5 5 partners32682_11637 partners32682_11642)
    (checked_append 11647 6 2 partners32682_11647 partners32682_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32683 : (List.range' 32683 1).all checkCoverage=true := indexed_coverage_range 32683 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32682 : (List.range' 32682 2).all checkCoverage=true :=
  (checked_append 32682 1 1 cornerCoverage32682 cornerBlock32683)
set_option maxRecDepth 20000 in
private theorem cornerBlock32684 : (List.range' 32684 1).all checkCoverage=true := indexed_coverage_range 32684 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32685_11637 : (List.range' 11637 5).all (neighborCheck 32685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32685_11642 : (List.range' 11642 5).all (neighborCheck 32685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32685_11647 : (List.range' 11647 6).all (neighborCheck 32685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32685_11653 : (List.range' 11653 2).all (neighborCheck 32685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32685 : (List.range' 32685 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32685 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 10 8
    (checked_append 11637 5 5 partners32685_11637 partners32685_11642)
    (checked_append 11647 6 2 partners32685_11647 partners32685_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32686 : (List.range' 32686 1).all checkCoverage=true := indexed_coverage_range 32686 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32684 : (List.range' 32684 3).all checkCoverage=true :=
  (checked_append 32684 1 2
    cornerBlock32684
    (checked_append 32685 1 1 cornerCoverage32685 cornerBlock32686))
set_option maxRecDepth 20000 in
private theorem cornerBlock32687 : (List.range' 32687 1).all checkCoverage=true := indexed_coverage_range 32687 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32688_11637 : (List.range' 11637 5).all (neighborCheck 32688)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32688_11642 : (List.range' 11642 5).all (neighborCheck 32688)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32688_11647 : (List.range' 11647 6).all (neighborCheck 32688)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32688_11653 : (List.range' 11653 2).all (neighborCheck 32688)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32688 : (List.range' 32688 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32688 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 10 8
    (checked_append 11637 5 5 partners32688_11637 partners32688_11642)
    (checked_append 11647 6 2 partners32688_11647 partners32688_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32689 : (List.range' 32689 1).all checkCoverage=true := indexed_coverage_range 32689 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32687 : (List.range' 32687 3).all checkCoverage=true :=
  (checked_append 32687 1 2
    cornerBlock32687
    (checked_append 32688 1 1 cornerCoverage32688 cornerBlock32689))
set_option maxRecDepth 20000 in
private theorem cornerBlock32690 : (List.range' 32690 1).all checkCoverage=true := indexed_coverage_range 32690 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32691_11637 : (List.range' 11637 5).all (neighborCheck 32691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32691_11642 : (List.range' 11642 5).all (neighborCheck 32691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32691_11647 : (List.range' 11647 5).all (neighborCheck 32691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32691_11652 : (List.range' 11652 3).all (neighborCheck 32691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32691 : (List.range' 32691 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32691 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 10 8
    (checked_append 11637 5 5 partners32691_11637 partners32691_11642)
    (checked_append 11647 5 3 partners32691_11647 partners32691_11652)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32692 : (List.range' 32692 2).all checkCoverage=true := indexed_coverage_range 32692 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32690 : (List.range' 32690 4).all checkCoverage=true :=
  (checked_append 32690 1 3
    cornerBlock32690
    (checked_append 32691 1 2 cornerCoverage32691 cornerBlock32692))
set_option maxRecDepth 20000 in
private theorem partners32694_11637 : (List.range' 11637 5).all (neighborCheck 32694)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32694_11642 : (List.range' 11642 5).all (neighborCheck 32694)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32694_11647 : (List.range' 11647 5).all (neighborCheck 32694)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32694_11652 : (List.range' 11652 3).all (neighborCheck 32694)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32694 : (List.range' 32694 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32694 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 10 8
    (checked_append 11637 5 5 partners32694_11637 partners32694_11642)
    (checked_append 11647 5 3 partners32694_11647 partners32694_11652)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32695 : (List.range' 32695 2).all checkCoverage=true := indexed_coverage_range 32695 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32694 : (List.range' 32694 3).all checkCoverage=true :=
  (checked_append 32694 1 2 cornerCoverage32694 cornerBlock32695)
set_option maxRecDepth 20000 in
theorem coverRun32697 : (List.range' 32697 4).all checkCoverage=true := indexed_coverage_range 32697 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32701 : (List.range' 32701 5).all checkCoverage=true := indexed_coverage_range 32701 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32706 : (List.range' 32706 6).all checkCoverage=true := indexed_coverage_range 32706 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32712 : (List.range' 32712 3).all checkCoverage=true := indexed_coverage_range 32712 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_14 (a : Nat) (lo : 32667≤a) (hi : a<32715) : checkCoverage a=true := by
  by_cases s32687 : a<32687
  ·
    by_cases s32676 : a<32676
    ·
      by_cases s32670 : a<32670
      ·
        exact List.all_eq_true.mp coverRun32667 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32673 : a<32673
        ·
          exact List.all_eq_true.mp coverRun32670 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32673 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32682 : a<32682
      ·
        by_cases s32679 : a<32679
        ·
          exact List.all_eq_true.mp coverRun32676 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32679 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32684 : a<32684
        ·
          exact List.all_eq_true.mp coverRun32682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32684 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32697 : a<32697
    ·
      by_cases s32690 : a<32690
      ·
        exact List.all_eq_true.mp coverRun32687 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32694 : a<32694
        ·
          exact List.all_eq_true.mp coverRun32690 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32694 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32706 : a<32706
      ·
        by_cases s32701 : a<32701
        ·
          exact List.all_eq_true.mp coverRun32697 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32701 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32712 : a<32712
        ·
          exact List.all_eq_true.mp coverRun32706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
