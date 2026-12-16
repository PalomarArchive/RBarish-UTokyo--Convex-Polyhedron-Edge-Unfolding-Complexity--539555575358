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
private theorem partners33651_6570 : (List.range' 6570 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6575 : (List.range' 6575 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6580 : (List.range' 6580 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6585 : (List.range' 6585 6).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6591 : (List.range' 6591 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6596 : (List.range' 6596 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6601 : (List.range' 6601 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6606 : (List.range' 6606 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6611 : (List.range' 6611 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6616 : (List.range' 6616 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6621 : (List.range' 6621 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6626 : (List.range' 6626 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6631 : (List.range' 6631 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6636 : (List.range' 6636 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6641 : (List.range' 6641 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6646 : (List.range' 6646 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6651 : (List.range' 6651 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6656 : (List.range' 6656 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6661 : (List.range' 6661 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6666 : (List.range' 6666 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6671 : (List.range' 6671 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6676 : (List.range' 6676 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6681 : (List.range' 6681 5).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33651_6686 : (List.range' 6686 3).all (neighborCheck 33651)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33651 : (List.range' 33651 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33651 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33651_6570
          (checked_append 6575 5 5 partners33651_6575 partners33651_6580))
        (checked_append 6585 6 10
          partners33651_6585
          (checked_append 6591 5 5 partners33651_6591 partners33651_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33651_6601
          (checked_append 6606 5 5 partners33651_6606 partners33651_6611))
        (checked_append 6616 5 10
          partners33651_6616
          (checked_append 6621 5 5 partners33651_6621 partners33651_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33651_6631
          (checked_append 6636 5 5 partners33651_6636 partners33651_6641))
        (checked_append 6646 5 10
          partners33651_6646
          (checked_append 6651 5 5 partners33651_6651 partners33651_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33651_6661
          (checked_append 6666 5 5 partners33651_6666 partners33651_6671))
        (checked_append 6676 5 8
          partners33651_6676
          (checked_append 6681 5 3 partners33651_6681 partners33651_6686))))))

theorem coverRun33651 : (List.range' 33651 1).all checkCoverage=true :=
  cornerCoverage33651
set_option maxRecDepth 20000 in
theorem coverRun33652 : (List.range' 33652 2).all checkCoverage=true := indexed_coverage_range 33652 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33654_6570 : (List.range' 6570 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6575 : (List.range' 6575 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6580 : (List.range' 6580 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6585 : (List.range' 6585 6).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6591 : (List.range' 6591 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6596 : (List.range' 6596 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6601 : (List.range' 6601 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6606 : (List.range' 6606 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6611 : (List.range' 6611 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6616 : (List.range' 6616 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6621 : (List.range' 6621 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6626 : (List.range' 6626 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6631 : (List.range' 6631 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6636 : (List.range' 6636 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6641 : (List.range' 6641 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6646 : (List.range' 6646 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6651 : (List.range' 6651 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6656 : (List.range' 6656 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6661 : (List.range' 6661 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6666 : (List.range' 6666 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6671 : (List.range' 6671 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6676 : (List.range' 6676 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6681 : (List.range' 6681 5).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33654_6686 : (List.range' 6686 3).all (neighborCheck 33654)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33654 : (List.range' 33654 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33654 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33654_6570
          (checked_append 6575 5 5 partners33654_6575 partners33654_6580))
        (checked_append 6585 6 10
          partners33654_6585
          (checked_append 6591 5 5 partners33654_6591 partners33654_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33654_6601
          (checked_append 6606 5 5 partners33654_6606 partners33654_6611))
        (checked_append 6616 5 10
          partners33654_6616
          (checked_append 6621 5 5 partners33654_6621 partners33654_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33654_6631
          (checked_append 6636 5 5 partners33654_6636 partners33654_6641))
        (checked_append 6646 5 10
          partners33654_6646
          (checked_append 6651 5 5 partners33654_6651 partners33654_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33654_6661
          (checked_append 6666 5 5 partners33654_6666 partners33654_6671))
        (checked_append 6676 5 8
          partners33654_6676
          (checked_append 6681 5 3 partners33654_6681 partners33654_6686))))))

theorem coverRun33654 : (List.range' 33654 1).all checkCoverage=true :=
  cornerCoverage33654
set_option maxRecDepth 20000 in
theorem coverRun33655 : (List.range' 33655 2).all checkCoverage=true := indexed_coverage_range 33655 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_6 (a : Nat) (lo : 33651≤a) (hi : a<33657) : checkCoverage a=true := by
  by_cases s33654 : a<33654
  ·
    by_cases s33652 : a<33652
    ·
      exact List.all_eq_true.mp coverRun33651 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33652 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33655 : a<33655
    ·
      exact List.all_eq_true.mp coverRun33654 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33655 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
