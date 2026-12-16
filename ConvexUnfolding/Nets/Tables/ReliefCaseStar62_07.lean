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
private theorem partners33657_6570 : (List.range' 6570 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6575 : (List.range' 6575 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6580 : (List.range' 6580 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6585 : (List.range' 6585 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6590 : (List.range' 6590 6).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6596 : (List.range' 6596 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6601 : (List.range' 6601 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6606 : (List.range' 6606 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6611 : (List.range' 6611 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6616 : (List.range' 6616 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6621 : (List.range' 6621 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6626 : (List.range' 6626 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6631 : (List.range' 6631 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6636 : (List.range' 6636 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6641 : (List.range' 6641 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6646 : (List.range' 6646 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6651 : (List.range' 6651 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6656 : (List.range' 6656 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6661 : (List.range' 6661 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6666 : (List.range' 6666 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6671 : (List.range' 6671 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6676 : (List.range' 6676 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6681 : (List.range' 6681 5).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33657_6686 : (List.range' 6686 3).all (neighborCheck 33657)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33657 : (List.range' 33657 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33657 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33657_6570
          (checked_append 6575 5 5 partners33657_6575 partners33657_6580))
        (checked_append 6585 5 11
          partners33657_6585
          (checked_append 6590 6 5 partners33657_6590 partners33657_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33657_6601
          (checked_append 6606 5 5 partners33657_6606 partners33657_6611))
        (checked_append 6616 5 10
          partners33657_6616
          (checked_append 6621 5 5 partners33657_6621 partners33657_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33657_6631
          (checked_append 6636 5 5 partners33657_6636 partners33657_6641))
        (checked_append 6646 5 10
          partners33657_6646
          (checked_append 6651 5 5 partners33657_6651 partners33657_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33657_6661
          (checked_append 6666 5 5 partners33657_6666 partners33657_6671))
        (checked_append 6676 5 8
          partners33657_6676
          (checked_append 6681 5 3 partners33657_6681 partners33657_6686))))))

theorem coverRun33657 : (List.range' 33657 1).all checkCoverage=true :=
  cornerCoverage33657
set_option maxRecDepth 20000 in
private theorem partners33658_7829 : (List.range' 7829 6).all (neighborCheck 33658)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33658_7835 : (List.range' 7835 5).all (neighborCheck 33658)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33658_7840 : (List.range' 7840 5).all (neighborCheck 33658)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33658_7845 : (List.range' 7845 2).all (neighborCheck 33658)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33658 : (List.range' 33658 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33658 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 6 5 partners33658_7829 partners33658_7835)
    (checked_append 7840 5 2 partners33658_7840 partners33658_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33659 : (List.range' 33659 1).all checkCoverage=true := indexed_coverage_range 33659 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33658 : (List.range' 33658 2).all checkCoverage=true :=
  (checked_append 33658 1 1 cornerCoverage33658 cornerBlock33659)
set_option maxRecDepth 20000 in
private theorem partners33660_6570 : (List.range' 6570 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6575 : (List.range' 6575 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6580 : (List.range' 6580 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6585 : (List.range' 6585 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6590 : (List.range' 6590 6).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6596 : (List.range' 6596 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6601 : (List.range' 6601 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6606 : (List.range' 6606 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6611 : (List.range' 6611 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6616 : (List.range' 6616 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6621 : (List.range' 6621 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6626 : (List.range' 6626 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6631 : (List.range' 6631 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6636 : (List.range' 6636 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6641 : (List.range' 6641 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6646 : (List.range' 6646 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6651 : (List.range' 6651 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6656 : (List.range' 6656 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6661 : (List.range' 6661 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6666 : (List.range' 6666 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6671 : (List.range' 6671 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6676 : (List.range' 6676 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6681 : (List.range' 6681 5).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33660_6686 : (List.range' 6686 3).all (neighborCheck 33660)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33660 : (List.range' 33660 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33660 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33660_6570
          (checked_append 6575 5 5 partners33660_6575 partners33660_6580))
        (checked_append 6585 5 11
          partners33660_6585
          (checked_append 6590 6 5 partners33660_6590 partners33660_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33660_6601
          (checked_append 6606 5 5 partners33660_6606 partners33660_6611))
        (checked_append 6616 5 10
          partners33660_6616
          (checked_append 6621 5 5 partners33660_6621 partners33660_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33660_6631
          (checked_append 6636 5 5 partners33660_6636 partners33660_6641))
        (checked_append 6646 5 10
          partners33660_6646
          (checked_append 6651 5 5 partners33660_6651 partners33660_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33660_6661
          (checked_append 6666 5 5 partners33660_6666 partners33660_6671))
        (checked_append 6676 5 8
          partners33660_6676
          (checked_append 6681 5 3 partners33660_6681 partners33660_6686))))))

theorem coverRun33660 : (List.range' 33660 1).all checkCoverage=true :=
  cornerCoverage33660
set_option maxRecDepth 20000 in
theorem coverRun33661 : (List.range' 33661 2).all checkCoverage=true := indexed_coverage_range 33661 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_7 (a : Nat) (lo : 33657≤a) (hi : a<33663) : checkCoverage a=true := by
  by_cases s33660 : a<33660
  ·
    by_cases s33658 : a<33658
    ·
      exact List.all_eq_true.mp coverRun33657 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33658 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33661 : a<33661
    ·
      exact List.all_eq_true.mp coverRun33660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33661 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
