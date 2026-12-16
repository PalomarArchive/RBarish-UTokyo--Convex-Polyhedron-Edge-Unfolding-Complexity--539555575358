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
private theorem partners33240_6570 : (List.range' 6570 6).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6576 : (List.range' 6576 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6581 : (List.range' 6581 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6586 : (List.range' 6586 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6591 : (List.range' 6591 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6596 : (List.range' 6596 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6601 : (List.range' 6601 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6606 : (List.range' 6606 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6611 : (List.range' 6611 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6616 : (List.range' 6616 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6621 : (List.range' 6621 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6626 : (List.range' 6626 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6631 : (List.range' 6631 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6636 : (List.range' 6636 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6641 : (List.range' 6641 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6646 : (List.range' 6646 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6651 : (List.range' 6651 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6656 : (List.range' 6656 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6661 : (List.range' 6661 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6666 : (List.range' 6666 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6671 : (List.range' 6671 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6676 : (List.range' 6676 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6681 : (List.range' 6681 5).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33240_6686 : (List.range' 6686 3).all (neighborCheck 33240)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33240 : (List.range' 33240 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33240 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 6 10
          partners33240_6570
          (checked_append 6576 5 5 partners33240_6576 partners33240_6581))
        (checked_append 6586 5 10
          partners33240_6586
          (checked_append 6591 5 5 partners33240_6591 partners33240_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33240_6601
          (checked_append 6606 5 5 partners33240_6606 partners33240_6611))
        (checked_append 6616 5 10
          partners33240_6616
          (checked_append 6621 5 5 partners33240_6621 partners33240_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33240_6631
          (checked_append 6636 5 5 partners33240_6636 partners33240_6641))
        (checked_append 6646 5 10
          partners33240_6646
          (checked_append 6651 5 5 partners33240_6651 partners33240_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33240_6661
          (checked_append 6666 5 5 partners33240_6666 partners33240_6671))
        (checked_append 6676 5 8
          partners33240_6676
          (checked_append 6681 5 3 partners33240_6681 partners33240_6686))))))

theorem coverRun33240 : (List.range' 33240 1).all checkCoverage=true :=
  cornerCoverage33240
set_option maxRecDepth 20000 in
theorem coverRun33241 : (List.range' 33241 2).all checkCoverage=true := indexed_coverage_range 33241 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33243_6570 : (List.range' 6570 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6575 : (List.range' 6575 6).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6581 : (List.range' 6581 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6586 : (List.range' 6586 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6591 : (List.range' 6591 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6596 : (List.range' 6596 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6601 : (List.range' 6601 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6606 : (List.range' 6606 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6611 : (List.range' 6611 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6616 : (List.range' 6616 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6621 : (List.range' 6621 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6626 : (List.range' 6626 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6631 : (List.range' 6631 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6636 : (List.range' 6636 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6641 : (List.range' 6641 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6646 : (List.range' 6646 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6651 : (List.range' 6651 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6656 : (List.range' 6656 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6661 : (List.range' 6661 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6666 : (List.range' 6666 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6671 : (List.range' 6671 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6676 : (List.range' 6676 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6681 : (List.range' 6681 5).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33243_6686 : (List.range' 6686 3).all (neighborCheck 33243)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33243 : (List.range' 33243 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33243 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 5 11
          partners33243_6570
          (checked_append 6575 6 5 partners33243_6575 partners33243_6581))
        (checked_append 6586 5 10
          partners33243_6586
          (checked_append 6591 5 5 partners33243_6591 partners33243_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33243_6601
          (checked_append 6606 5 5 partners33243_6606 partners33243_6611))
        (checked_append 6616 5 10
          partners33243_6616
          (checked_append 6621 5 5 partners33243_6621 partners33243_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33243_6631
          (checked_append 6636 5 5 partners33243_6636 partners33243_6641))
        (checked_append 6646 5 10
          partners33243_6646
          (checked_append 6651 5 5 partners33243_6651 partners33243_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33243_6661
          (checked_append 6666 5 5 partners33243_6666 partners33243_6671))
        (checked_append 6676 5 8
          partners33243_6676
          (checked_append 6681 5 3 partners33243_6681 partners33243_6686))))))

theorem coverRun33243 : (List.range' 33243 1).all checkCoverage=true :=
  cornerCoverage33243
set_option maxRecDepth 20000 in
theorem coverRun33244 : (List.range' 33244 2).all checkCoverage=true := indexed_coverage_range 33244 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar61_11 (a : Nat) (lo : 33240≤a) (hi : a<33246) : checkCoverage a=true := by
  by_cases s33243 : a<33243
  ·
    by_cases s33241 : a<33241
    ·
      exact List.all_eq_true.mp coverRun33240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33241 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33244 : a<33244
    ·
      exact List.all_eq_true.mp coverRun33243 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
