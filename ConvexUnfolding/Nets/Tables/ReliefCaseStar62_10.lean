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
private theorem partners33675_6570 : (List.range' 6570 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6575 : (List.range' 6575 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6580 : (List.range' 6580 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6585 : (List.range' 6585 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6590 : (List.range' 6590 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6595 : (List.range' 6595 6).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6601 : (List.range' 6601 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6606 : (List.range' 6606 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6611 : (List.range' 6611 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6616 : (List.range' 6616 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6621 : (List.range' 6621 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6626 : (List.range' 6626 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6631 : (List.range' 6631 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6636 : (List.range' 6636 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6641 : (List.range' 6641 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6646 : (List.range' 6646 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6651 : (List.range' 6651 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6656 : (List.range' 6656 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6661 : (List.range' 6661 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6666 : (List.range' 6666 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6671 : (List.range' 6671 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6676 : (List.range' 6676 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6681 : (List.range' 6681 5).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33675_6686 : (List.range' 6686 3).all (neighborCheck 33675)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33675 : (List.range' 33675 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33675 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33675_6570
          (checked_append 6575 5 5 partners33675_6575 partners33675_6580))
        (checked_append 6585 5 11
          partners33675_6585
          (checked_append 6590 5 6 partners33675_6590 partners33675_6595)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33675_6601
          (checked_append 6606 5 5 partners33675_6606 partners33675_6611))
        (checked_append 6616 5 10
          partners33675_6616
          (checked_append 6621 5 5 partners33675_6621 partners33675_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33675_6631
          (checked_append 6636 5 5 partners33675_6636 partners33675_6641))
        (checked_append 6646 5 10
          partners33675_6646
          (checked_append 6651 5 5 partners33675_6651 partners33675_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33675_6661
          (checked_append 6666 5 5 partners33675_6666 partners33675_6671))
        (checked_append 6676 5 8
          partners33675_6676
          (checked_append 6681 5 3 partners33675_6681 partners33675_6686))))))

theorem coverRun33675 : (List.range' 33675 1).all checkCoverage=true :=
  cornerCoverage33675
set_option maxRecDepth 20000 in
theorem coverRun33676 : (List.range' 33676 2).all checkCoverage=true := indexed_coverage_range 33676 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33678_6570 : (List.range' 6570 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6575 : (List.range' 6575 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6580 : (List.range' 6580 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6585 : (List.range' 6585 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6590 : (List.range' 6590 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6595 : (List.range' 6595 6).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6601 : (List.range' 6601 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6606 : (List.range' 6606 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6611 : (List.range' 6611 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6616 : (List.range' 6616 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6621 : (List.range' 6621 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6626 : (List.range' 6626 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6631 : (List.range' 6631 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6636 : (List.range' 6636 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6641 : (List.range' 6641 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6646 : (List.range' 6646 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6651 : (List.range' 6651 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6656 : (List.range' 6656 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6661 : (List.range' 6661 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6666 : (List.range' 6666 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6671 : (List.range' 6671 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6676 : (List.range' 6676 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6681 : (List.range' 6681 5).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33678_6686 : (List.range' 6686 3).all (neighborCheck 33678)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33678 : (List.range' 33678 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33678 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33678_6570
          (checked_append 6575 5 5 partners33678_6575 partners33678_6580))
        (checked_append 6585 5 11
          partners33678_6585
          (checked_append 6590 5 6 partners33678_6590 partners33678_6595)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33678_6601
          (checked_append 6606 5 5 partners33678_6606 partners33678_6611))
        (checked_append 6616 5 10
          partners33678_6616
          (checked_append 6621 5 5 partners33678_6621 partners33678_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33678_6631
          (checked_append 6636 5 5 partners33678_6636 partners33678_6641))
        (checked_append 6646 5 10
          partners33678_6646
          (checked_append 6651 5 5 partners33678_6651 partners33678_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33678_6661
          (checked_append 6666 5 5 partners33678_6666 partners33678_6671))
        (checked_append 6676 5 8
          partners33678_6676
          (checked_append 6681 5 3 partners33678_6681 partners33678_6686))))))

theorem coverRun33678 : (List.range' 33678 1).all checkCoverage=true :=
  cornerCoverage33678
set_option maxRecDepth 20000 in
theorem coverRun33679 : (List.range' 33679 2).all checkCoverage=true := indexed_coverage_range 33679 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_10 (a : Nat) (lo : 33675≤a) (hi : a<33681) : checkCoverage a=true := by
  by_cases s33678 : a<33678
  ·
    by_cases s33676 : a<33676
    ·
      exact List.all_eq_true.mp coverRun33675 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33676 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33679 : a<33679
    ·
      exact List.all_eq_true.mp coverRun33678 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33679 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
