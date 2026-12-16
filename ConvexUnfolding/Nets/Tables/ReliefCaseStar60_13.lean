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
theorem coverRun32616 : (List.range' 32616 6).all checkCoverage=true := indexed_coverage_range 32616 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32622_11255 : (List.range' 11255 5).all (neighborCheck 32622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32622_11260 : (List.range' 11260 6).all (neighborCheck 32622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32622_11266 : (List.range' 11266 2).all (neighborCheck 32622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32622 : (List.range' 32622 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32622 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 5 8
    partners32622_11255
    (checked_append 11260 6 2 partners32622_11260 partners32622_11266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32623 : (List.range' 32623 2).all checkCoverage=true := indexed_coverage_range 32623 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32622 : (List.range' 32622 3).all checkCoverage=true :=
  (checked_append 32622 1 2 cornerCoverage32622 cornerBlock32623)
set_option maxRecDepth 20000 in
private theorem partners32625_11255 : (List.range' 11255 5).all (neighborCheck 32625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32625_11260 : (List.range' 11260 6).all (neighborCheck 32625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32625_11266 : (List.range' 11266 2).all (neighborCheck 32625)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32625 : (List.range' 32625 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32625 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 5 8
    partners32625_11255
    (checked_append 11260 6 2 partners32625_11260 partners32625_11266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32626 : (List.range' 32626 2).all checkCoverage=true := indexed_coverage_range 32626 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32625 : (List.range' 32625 3).all checkCoverage=true :=
  (checked_append 32625 1 2 cornerCoverage32625 cornerBlock32626)
set_option maxRecDepth 20000 in
private theorem partners32628_11255 : (List.range' 11255 5).all (neighborCheck 32628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32628_11260 : (List.range' 11260 6).all (neighborCheck 32628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32628_11266 : (List.range' 11266 2).all (neighborCheck 32628)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32628 : (List.range' 32628 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32628 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 5 8
    partners32628_11255
    (checked_append 11260 6 2 partners32628_11260 partners32628_11266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32629 : (List.range' 32629 2).all checkCoverage=true := indexed_coverage_range 32629 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32628 : (List.range' 32628 3).all checkCoverage=true :=
  (checked_append 32628 1 2 cornerCoverage32628 cornerBlock32629)
set_option maxRecDepth 20000 in
private theorem partners32631_11255 : (List.range' 11255 5).all (neighborCheck 32631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32631_11260 : (List.range' 11260 6).all (neighborCheck 32631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32631_11266 : (List.range' 11266 2).all (neighborCheck 32631)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32631 : (List.range' 32631 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32631 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 5 8
    partners32631_11255
    (checked_append 11260 6 2 partners32631_11260 partners32631_11266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32632 : (List.range' 32632 2).all checkCoverage=true := indexed_coverage_range 32632 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32631 : (List.range' 32631 3).all checkCoverage=true :=
  (checked_append 32631 1 2 cornerCoverage32631 cornerBlock32632)
set_option maxRecDepth 20000 in
private theorem partners32634_11255 : (List.range' 11255 5).all (neighborCheck 32634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32634_11260 : (List.range' 11260 6).all (neighborCheck 32634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32634_11266 : (List.range' 11266 2).all (neighborCheck 32634)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32634 : (List.range' 32634 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32634 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 5 8
    partners32634_11255
    (checked_append 11260 6 2 partners32634_11260 partners32634_11266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32635 : (List.range' 32635 2).all checkCoverage=true := indexed_coverage_range 32635 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32634 : (List.range' 32634 3).all checkCoverage=true :=
  (checked_append 32634 1 2 cornerCoverage32634 cornerBlock32635)
set_option maxRecDepth 20000 in
private theorem partners32637_11255 : (List.range' 11255 5).all (neighborCheck 32637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32637_11260 : (List.range' 11260 5).all (neighborCheck 32637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32637_11265 : (List.range' 11265 3).all (neighborCheck 32637)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32637 : (List.range' 32637 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32637 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 5 8
    partners32637_11255
    (checked_append 11260 5 3 partners32637_11260 partners32637_11265)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32638 : (List.range' 32638 2).all checkCoverage=true := indexed_coverage_range 32638 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32637 : (List.range' 32637 3).all checkCoverage=true :=
  (checked_append 32637 1 2 cornerCoverage32637 cornerBlock32638)
set_option maxRecDepth 20000 in
private theorem partners32640_11255 : (List.range' 11255 5).all (neighborCheck 32640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32640_11260 : (List.range' 11260 5).all (neighborCheck 32640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32640_11265 : (List.range' 11265 3).all (neighborCheck 32640)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32640 : (List.range' 32640 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32640 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 5 8
    partners32640_11255
    (checked_append 11260 5 3 partners32640_11260 partners32640_11265)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32641 : (List.range' 32641 4).all checkCoverage=true := indexed_coverage_range 32641 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32640 : (List.range' 32640 5).all checkCoverage=true :=
  (checked_append 32640 1 4 cornerCoverage32640 cornerBlock32641)
set_option maxRecDepth 20000 in
theorem coverRun32645 : (List.range' 32645 6).all checkCoverage=true := indexed_coverage_range 32645 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32651 : (List.range' 32651 4).all checkCoverage=true := indexed_coverage_range 32651 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32655_11637 : (List.range' 11637 6).all (neighborCheck 32655)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32655_11643 : (List.range' 11643 5).all (neighborCheck 32655)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32655_11648 : (List.range' 11648 5).all (neighborCheck 32655)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32655_11653 : (List.range' 11653 2).all (neighborCheck 32655)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32655 : (List.range' 32655 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32655 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 6 5 partners32655_11637 partners32655_11643)
    (checked_append 11648 5 2 partners32655_11648 partners32655_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32656 : (List.range' 32656 1).all checkCoverage=true := indexed_coverage_range 32656 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32655 : (List.range' 32655 2).all checkCoverage=true :=
  (checked_append 32655 1 1 cornerCoverage32655 cornerBlock32656)
set_option maxRecDepth 20000 in
private theorem cornerBlock32657 : (List.range' 32657 1).all checkCoverage=true := indexed_coverage_range 32657 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32658_11637 : (List.range' 11637 6).all (neighborCheck 32658)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32658_11643 : (List.range' 11643 5).all (neighborCheck 32658)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32658_11648 : (List.range' 11648 5).all (neighborCheck 32658)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32658_11653 : (List.range' 11653 2).all (neighborCheck 32658)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32658 : (List.range' 32658 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32658 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 6 5 partners32658_11637 partners32658_11643)
    (checked_append 11648 5 2 partners32658_11648 partners32658_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32659 : (List.range' 32659 1).all checkCoverage=true := indexed_coverage_range 32659 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32657 : (List.range' 32657 3).all checkCoverage=true :=
  (checked_append 32657 1 2
    cornerBlock32657
    (checked_append 32658 1 1 cornerCoverage32658 cornerBlock32659))
set_option maxRecDepth 20000 in
private theorem cornerBlock32660 : (List.range' 32660 1).all checkCoverage=true := indexed_coverage_range 32660 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32661_11637 : (List.range' 11637 5).all (neighborCheck 32661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32661_11642 : (List.range' 11642 6).all (neighborCheck 32661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32661_11648 : (List.range' 11648 5).all (neighborCheck 32661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32661_11653 : (List.range' 11653 2).all (neighborCheck 32661)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32661 : (List.range' 32661 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32661 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 5 6 partners32661_11637 partners32661_11642)
    (checked_append 11648 5 2 partners32661_11648 partners32661_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32662 : (List.range' 32662 1).all checkCoverage=true := indexed_coverage_range 32662 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32660 : (List.range' 32660 3).all checkCoverage=true :=
  (checked_append 32660 1 2
    cornerBlock32660
    (checked_append 32661 1 1 cornerCoverage32661 cornerBlock32662))
set_option maxRecDepth 20000 in
private theorem cornerBlock32663 : (List.range' 32663 1).all checkCoverage=true := indexed_coverage_range 32663 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32664_11637 : (List.range' 11637 5).all (neighborCheck 32664)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32664_11642 : (List.range' 11642 6).all (neighborCheck 32664)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32664_11648 : (List.range' 11648 5).all (neighborCheck 32664)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32664_11653 : (List.range' 11653 2).all (neighborCheck 32664)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32664 : (List.range' 32664 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32664 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 5 6 partners32664_11637 partners32664_11642)
    (checked_append 11648 5 2 partners32664_11648 partners32664_11653)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32665 : (List.range' 32665 2).all checkCoverage=true := indexed_coverage_range 32665 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32663 : (List.range' 32663 4).all checkCoverage=true :=
  (checked_append 32663 1 3
    cornerBlock32663
    (checked_append 32664 1 2 cornerCoverage32664 cornerBlock32665))
theorem coverageStar60_13 (a : Nat) (lo : 32616≤a) (hi : a<32667) : checkCoverage a=true := by
  by_cases s32640 : a<32640
  ·
    by_cases s32628 : a<32628
    ·
      by_cases s32622 : a<32622
      ·
        exact List.all_eq_true.mp coverRun32616 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32625 : a<32625
        ·
          exact List.all_eq_true.mp coverRun32622 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32625 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32634 : a<32634
      ·
        by_cases s32631 : a<32631
        ·
          exact List.all_eq_true.mp coverRun32628 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32631 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32637 : a<32637
        ·
          exact List.all_eq_true.mp coverRun32634 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32637 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32655 : a<32655
    ·
      by_cases s32645 : a<32645
      ·
        exact List.all_eq_true.mp coverRun32640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32651 : a<32651
        ·
          exact List.all_eq_true.mp coverRun32645 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32651 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32660 : a<32660
      ·
        by_cases s32657 : a<32657
        ·
          exact List.all_eq_true.mp coverRun32655 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32657 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32663 : a<32663
        ·
          exact List.all_eq_true.mp coverRun32660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32663 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
