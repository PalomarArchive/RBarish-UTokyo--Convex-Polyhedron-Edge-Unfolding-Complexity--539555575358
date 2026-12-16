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
private theorem partners33645_6570 : (List.range' 6570 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6575 : (List.range' 6575 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6580 : (List.range' 6580 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6585 : (List.range' 6585 6).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6591 : (List.range' 6591 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6596 : (List.range' 6596 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6601 : (List.range' 6601 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6606 : (List.range' 6606 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6611 : (List.range' 6611 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6616 : (List.range' 6616 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6621 : (List.range' 6621 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6626 : (List.range' 6626 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6631 : (List.range' 6631 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6636 : (List.range' 6636 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6641 : (List.range' 6641 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6646 : (List.range' 6646 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6651 : (List.range' 6651 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6656 : (List.range' 6656 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6661 : (List.range' 6661 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6666 : (List.range' 6666 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6671 : (List.range' 6671 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6676 : (List.range' 6676 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6681 : (List.range' 6681 5).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33645_6686 : (List.range' 6686 3).all (neighborCheck 33645)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33645 : (List.range' 33645 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33645 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33645_6570
          (checked_append 6575 5 5 partners33645_6575 partners33645_6580))
        (checked_append 6585 6 10
          partners33645_6585
          (checked_append 6591 5 5 partners33645_6591 partners33645_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33645_6601
          (checked_append 6606 5 5 partners33645_6606 partners33645_6611))
        (checked_append 6616 5 10
          partners33645_6616
          (checked_append 6621 5 5 partners33645_6621 partners33645_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33645_6631
          (checked_append 6636 5 5 partners33645_6636 partners33645_6641))
        (checked_append 6646 5 10
          partners33645_6646
          (checked_append 6651 5 5 partners33645_6651 partners33645_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33645_6661
          (checked_append 6666 5 5 partners33645_6666 partners33645_6671))
        (checked_append 6676 5 8
          partners33645_6676
          (checked_append 6681 5 3 partners33645_6681 partners33645_6686))))))

theorem coverRun33645 : (List.range' 33645 1).all checkCoverage=true :=
  cornerCoverage33645
set_option maxRecDepth 20000 in
private theorem partners33646_7692 : (List.range' 7692 6).all (neighborCheck 33646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33646_7698 : (List.range' 7698 5).all (neighborCheck 33646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33646_7703 : (List.range' 7703 5).all (neighborCheck 33646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33646 : (List.range' 33646 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33646 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 6 10
    partners33646_7692
    (checked_append 7698 5 5 partners33646_7698 partners33646_7703)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33647 : (List.range' 33647 1).all checkCoverage=true := indexed_coverage_range 33647 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33646 : (List.range' 33646 2).all checkCoverage=true :=
  (checked_append 33646 1 1 cornerCoverage33646 cornerBlock33647)
set_option maxRecDepth 20000 in
private theorem partners33648_6570 : (List.range' 6570 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6575 : (List.range' 6575 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6580 : (List.range' 6580 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6585 : (List.range' 6585 6).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6591 : (List.range' 6591 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6596 : (List.range' 6596 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6601 : (List.range' 6601 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6606 : (List.range' 6606 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6611 : (List.range' 6611 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6616 : (List.range' 6616 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6621 : (List.range' 6621 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6626 : (List.range' 6626 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6631 : (List.range' 6631 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6636 : (List.range' 6636 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6641 : (List.range' 6641 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6646 : (List.range' 6646 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6651 : (List.range' 6651 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6656 : (List.range' 6656 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6661 : (List.range' 6661 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6666 : (List.range' 6666 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6671 : (List.range' 6671 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6676 : (List.range' 6676 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6681 : (List.range' 6681 5).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33648_6686 : (List.range' 6686 3).all (neighborCheck 33648)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33648 : (List.range' 33648 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33648 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33648_6570
          (checked_append 6575 5 5 partners33648_6575 partners33648_6580))
        (checked_append 6585 6 10
          partners33648_6585
          (checked_append 6591 5 5 partners33648_6591 partners33648_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33648_6601
          (checked_append 6606 5 5 partners33648_6606 partners33648_6611))
        (checked_append 6616 5 10
          partners33648_6616
          (checked_append 6621 5 5 partners33648_6621 partners33648_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33648_6631
          (checked_append 6636 5 5 partners33648_6636 partners33648_6641))
        (checked_append 6646 5 10
          partners33648_6646
          (checked_append 6651 5 5 partners33648_6651 partners33648_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33648_6661
          (checked_append 6666 5 5 partners33648_6666 partners33648_6671))
        (checked_append 6676 5 8
          partners33648_6676
          (checked_append 6681 5 3 partners33648_6681 partners33648_6686))))))

theorem coverRun33648 : (List.range' 33648 1).all checkCoverage=true :=
  cornerCoverage33648
set_option maxRecDepth 20000 in
private theorem partners33649_7652 : (List.range' 7652 6).all (neighborCheck 33649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33649_7658 : (List.range' 7658 5).all (neighborCheck 33649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33649_7663 : (List.range' 7663 1).all (neighborCheck 33649)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33649 : (List.range' 33649 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33649 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 6 6
    partners33649_7652
    (checked_append 7658 5 1 partners33649_7658 partners33649_7663)))

theorem coverRun33649 : (List.range' 33649 1).all checkCoverage=true :=
  cornerCoverage33649
set_option maxRecDepth 20000 in
private theorem partners33650_7829 : (List.range' 7829 6).all (neighborCheck 33650)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33650_7835 : (List.range' 7835 5).all (neighborCheck 33650)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33650_7840 : (List.range' 7840 5).all (neighborCheck 33650)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33650_7845 : (List.range' 7845 2).all (neighborCheck 33650)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33650 : (List.range' 33650 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33650 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 6 5 partners33650_7829 partners33650_7835)
    (checked_append 7840 5 2 partners33650_7840 partners33650_7845)))

theorem coverRun33650 : (List.range' 33650 1).all checkCoverage=true :=
  cornerCoverage33650
theorem coverageStar62_5 (a : Nat) (lo : 33645≤a) (hi : a<33651) : checkCoverage a=true := by
  by_cases s33648 : a<33648
  ·
    by_cases s33646 : a<33646
    ·
      exact List.all_eq_true.mp coverRun33645 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33646 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33649 : a<33649
    ·
      exact List.all_eq_true.mp coverRun33648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33650 : a<33650
      ·
        exact List.all_eq_true.mp coverRun33649 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
