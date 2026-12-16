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
private theorem partners33642_6570 : (List.range' 6570 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6575 : (List.range' 6575 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6580 : (List.range' 6580 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6585 : (List.range' 6585 6).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6591 : (List.range' 6591 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6596 : (List.range' 6596 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6601 : (List.range' 6601 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6606 : (List.range' 6606 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6611 : (List.range' 6611 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6616 : (List.range' 6616 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6621 : (List.range' 6621 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6626 : (List.range' 6626 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6631 : (List.range' 6631 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6636 : (List.range' 6636 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6641 : (List.range' 6641 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6646 : (List.range' 6646 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6651 : (List.range' 6651 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6656 : (List.range' 6656 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6661 : (List.range' 6661 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6666 : (List.range' 6666 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6671 : (List.range' 6671 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6676 : (List.range' 6676 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6681 : (List.range' 6681 5).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33642_6686 : (List.range' 6686 3).all (neighborCheck 33642)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33642 : (List.range' 33642 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33642 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33642_6570
          (checked_append 6575 5 5 partners33642_6575 partners33642_6580))
        (checked_append 6585 6 10
          partners33642_6585
          (checked_append 6591 5 5 partners33642_6591 partners33642_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33642_6601
          (checked_append 6606 5 5 partners33642_6606 partners33642_6611))
        (checked_append 6616 5 10
          partners33642_6616
          (checked_append 6621 5 5 partners33642_6621 partners33642_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33642_6631
          (checked_append 6636 5 5 partners33642_6636 partners33642_6641))
        (checked_append 6646 5 10
          partners33642_6646
          (checked_append 6651 5 5 partners33642_6651 partners33642_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33642_6661
          (checked_append 6666 5 5 partners33642_6666 partners33642_6671))
        (checked_append 6676 5 8
          partners33642_6676
          (checked_append 6681 5 3 partners33642_6681 partners33642_6686))))))

theorem coverRun33642 : (List.range' 33642 1).all checkCoverage=true :=
  cornerCoverage33642
set_option maxRecDepth 20000 in
private theorem partners33643_6467 : (List.range' 6467 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6472 : (List.range' 6472 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6477 : (List.range' 6477 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6482 : (List.range' 6482 6).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6488 : (List.range' 6488 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6493 : (List.range' 6493 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6498 : (List.range' 6498 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6503 : (List.range' 6503 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6508 : (List.range' 6508 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6513 : (List.range' 6513 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6518 : (List.range' 6518 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6523 : (List.range' 6523 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6528 : (List.range' 6528 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6533 : (List.range' 6533 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6538 : (List.range' 6538 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6543 : (List.range' 6543 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6548 : (List.range' 6548 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6553 : (List.range' 6553 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6558 : (List.range' 6558 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6563 : (List.range' 6563 5).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33643_6568 : (List.range' 6568 2).all (neighborCheck 33643)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33643 : (List.range' 33643 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33643 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners33643_6467 partners33643_6472)
        (checked_append 6477 5 11
          partners33643_6477
          (checked_append 6482 6 5 partners33643_6482 partners33643_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners33643_6493 partners33643_6498)
        (checked_append 6503 5 10
          partners33643_6503
          (checked_append 6508 5 5 partners33643_6508 partners33643_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33643_6518 partners33643_6523)
        (checked_append 6528 5 10
          partners33643_6528
          (checked_append 6533 5 5 partners33643_6533 partners33643_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33643_6543
          (checked_append 6548 5 5 partners33643_6548 partners33643_6553))
        (checked_append 6558 5 7
          partners33643_6558
          (checked_append 6563 5 2 partners33643_6563 partners33643_6568))))))

theorem coverRun33643 : (List.range' 33643 1).all checkCoverage=true :=
  cornerCoverage33643
set_option maxRecDepth 20000 in
theorem coverRun33644 : (List.range' 33644 1).all checkCoverage=true := indexed_coverage_range 33644 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_4 (a : Nat) (lo : 33642≤a) (hi : a<33645) : checkCoverage a=true := by
  by_cases s33643 : a<33643
  ·
    exact List.all_eq_true.mp coverRun33642 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33644 : a<33644
    ·
      exact List.all_eq_true.mp coverRun33643 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
