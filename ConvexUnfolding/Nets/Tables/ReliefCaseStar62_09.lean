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
private theorem partners33669_6570 : (List.range' 6570 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6575 : (List.range' 6575 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6580 : (List.range' 6580 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6585 : (List.range' 6585 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6590 : (List.range' 6590 6).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6596 : (List.range' 6596 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6601 : (List.range' 6601 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6606 : (List.range' 6606 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6611 : (List.range' 6611 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6616 : (List.range' 6616 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6621 : (List.range' 6621 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6626 : (List.range' 6626 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6631 : (List.range' 6631 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6636 : (List.range' 6636 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6641 : (List.range' 6641 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6646 : (List.range' 6646 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6651 : (List.range' 6651 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6656 : (List.range' 6656 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6661 : (List.range' 6661 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6666 : (List.range' 6666 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6671 : (List.range' 6671 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6676 : (List.range' 6676 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6681 : (List.range' 6681 5).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33669_6686 : (List.range' 6686 3).all (neighborCheck 33669)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33669 : (List.range' 33669 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33669 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33669_6570
          (checked_append 6575 5 5 partners33669_6575 partners33669_6580))
        (checked_append 6585 5 11
          partners33669_6585
          (checked_append 6590 6 5 partners33669_6590 partners33669_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33669_6601
          (checked_append 6606 5 5 partners33669_6606 partners33669_6611))
        (checked_append 6616 5 10
          partners33669_6616
          (checked_append 6621 5 5 partners33669_6621 partners33669_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33669_6631
          (checked_append 6636 5 5 partners33669_6636 partners33669_6641))
        (checked_append 6646 5 10
          partners33669_6646
          (checked_append 6651 5 5 partners33669_6651 partners33669_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33669_6661
          (checked_append 6666 5 5 partners33669_6666 partners33669_6671))
        (checked_append 6676 5 8
          partners33669_6676
          (checked_append 6681 5 3 partners33669_6681 partners33669_6686))))))

theorem coverRun33669 : (List.range' 33669 1).all checkCoverage=true :=
  cornerCoverage33669
set_option maxRecDepth 20000 in
theorem coverRun33670 : (List.range' 33670 2).all checkCoverage=true := indexed_coverage_range 33670 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33672_6570 : (List.range' 6570 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6575 : (List.range' 6575 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6580 : (List.range' 6580 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6585 : (List.range' 6585 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6590 : (List.range' 6590 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6595 : (List.range' 6595 6).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6601 : (List.range' 6601 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6606 : (List.range' 6606 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6611 : (List.range' 6611 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6616 : (List.range' 6616 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6621 : (List.range' 6621 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6626 : (List.range' 6626 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6631 : (List.range' 6631 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6636 : (List.range' 6636 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6641 : (List.range' 6641 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6646 : (List.range' 6646 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6651 : (List.range' 6651 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6656 : (List.range' 6656 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6661 : (List.range' 6661 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6666 : (List.range' 6666 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6671 : (List.range' 6671 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6676 : (List.range' 6676 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6681 : (List.range' 6681 5).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33672_6686 : (List.range' 6686 3).all (neighborCheck 33672)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33672 : (List.range' 33672 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33672 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33672_6570
          (checked_append 6575 5 5 partners33672_6575 partners33672_6580))
        (checked_append 6585 5 11
          partners33672_6585
          (checked_append 6590 5 6 partners33672_6590 partners33672_6595)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33672_6601
          (checked_append 6606 5 5 partners33672_6606 partners33672_6611))
        (checked_append 6616 5 10
          partners33672_6616
          (checked_append 6621 5 5 partners33672_6621 partners33672_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33672_6631
          (checked_append 6636 5 5 partners33672_6636 partners33672_6641))
        (checked_append 6646 5 10
          partners33672_6646
          (checked_append 6651 5 5 partners33672_6651 partners33672_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33672_6661
          (checked_append 6666 5 5 partners33672_6666 partners33672_6671))
        (checked_append 6676 5 8
          partners33672_6676
          (checked_append 6681 5 3 partners33672_6681 partners33672_6686))))))

theorem coverRun33672 : (List.range' 33672 1).all checkCoverage=true :=
  cornerCoverage33672
set_option maxRecDepth 20000 in
private theorem cornerBlock33673 : (List.range' 33673 1).all checkCoverage=true := indexed_coverage_range 33673 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33674_7652 : (List.range' 7652 6).all (neighborCheck 33674)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33674_7658 : (List.range' 7658 5).all (neighborCheck 33674)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33674_7663 : (List.range' 7663 1).all (neighborCheck 33674)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33674 : (List.range' 33674 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33674 7652 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7652 6 6
    partners33674_7652
    (checked_append 7658 5 1 partners33674_7658 partners33674_7663)))

theorem coverRun33673 : (List.range' 33673 2).all checkCoverage=true :=
  (checked_append 33673 1 1 cornerBlock33673 cornerCoverage33674)
theorem coverageStar62_9 (a : Nat) (lo : 33669≤a) (hi : a<33675) : checkCoverage a=true := by
  by_cases s33672 : a<33672
  ·
    by_cases s33670 : a<33670
    ·
      exact List.all_eq_true.mp coverRun33669 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33670 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33673 : a<33673
    ·
      exact List.all_eq_true.mp coverRun33672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33673 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
