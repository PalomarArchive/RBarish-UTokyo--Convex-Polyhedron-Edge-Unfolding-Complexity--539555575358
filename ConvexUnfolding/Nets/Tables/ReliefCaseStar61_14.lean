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
private theorem partners33258_6570 : (List.range' 6570 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6575 : (List.range' 6575 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6580 : (List.range' 6580 6).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6586 : (List.range' 6586 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6591 : (List.range' 6591 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6596 : (List.range' 6596 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6601 : (List.range' 6601 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6606 : (List.range' 6606 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6611 : (List.range' 6611 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6616 : (List.range' 6616 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6621 : (List.range' 6621 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6626 : (List.range' 6626 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6631 : (List.range' 6631 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6636 : (List.range' 6636 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6641 : (List.range' 6641 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6646 : (List.range' 6646 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6651 : (List.range' 6651 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6656 : (List.range' 6656 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6661 : (List.range' 6661 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6666 : (List.range' 6666 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6671 : (List.range' 6671 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6676 : (List.range' 6676 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6681 : (List.range' 6681 5).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33258_6686 : (List.range' 6686 3).all (neighborCheck 33258)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33258 : (List.range' 33258 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33258 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 5 11
          partners33258_6570
          (checked_append 6575 5 6 partners33258_6575 partners33258_6580))
        (checked_append 6586 5 10
          partners33258_6586
          (checked_append 6591 5 5 partners33258_6591 partners33258_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33258_6601
          (checked_append 6606 5 5 partners33258_6606 partners33258_6611))
        (checked_append 6616 5 10
          partners33258_6616
          (checked_append 6621 5 5 partners33258_6621 partners33258_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33258_6631
          (checked_append 6636 5 5 partners33258_6636 partners33258_6641))
        (checked_append 6646 5 10
          partners33258_6646
          (checked_append 6651 5 5 partners33258_6651 partners33258_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33258_6661
          (checked_append 6666 5 5 partners33258_6666 partners33258_6671))
        (checked_append 6676 5 8
          partners33258_6676
          (checked_append 6681 5 3 partners33258_6681 partners33258_6686))))))

theorem coverRun33258 : (List.range' 33258 1).all checkCoverage=true :=
  cornerCoverage33258
set_option maxRecDepth 20000 in
theorem coverRun33259 : (List.range' 33259 2).all checkCoverage=true := indexed_coverage_range 33259 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33261_6570 : (List.range' 6570 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6575 : (List.range' 6575 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6580 : (List.range' 6580 6).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6586 : (List.range' 6586 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6591 : (List.range' 6591 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6596 : (List.range' 6596 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6601 : (List.range' 6601 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6606 : (List.range' 6606 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6611 : (List.range' 6611 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6616 : (List.range' 6616 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6621 : (List.range' 6621 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6626 : (List.range' 6626 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6631 : (List.range' 6631 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6636 : (List.range' 6636 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6641 : (List.range' 6641 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6646 : (List.range' 6646 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6651 : (List.range' 6651 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6656 : (List.range' 6656 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6661 : (List.range' 6661 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6666 : (List.range' 6666 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6671 : (List.range' 6671 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6676 : (List.range' 6676 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6681 : (List.range' 6681 5).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33261_6686 : (List.range' 6686 3).all (neighborCheck 33261)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33261 : (List.range' 33261 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33261 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 5 11
          partners33261_6570
          (checked_append 6575 5 6 partners33261_6575 partners33261_6580))
        (checked_append 6586 5 10
          partners33261_6586
          (checked_append 6591 5 5 partners33261_6591 partners33261_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33261_6601
          (checked_append 6606 5 5 partners33261_6606 partners33261_6611))
        (checked_append 6616 5 10
          partners33261_6616
          (checked_append 6621 5 5 partners33261_6621 partners33261_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33261_6631
          (checked_append 6636 5 5 partners33261_6636 partners33261_6641))
        (checked_append 6646 5 10
          partners33261_6646
          (checked_append 6651 5 5 partners33261_6651 partners33261_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33261_6661
          (checked_append 6666 5 5 partners33261_6666 partners33261_6671))
        (checked_append 6676 5 8
          partners33261_6676
          (checked_append 6681 5 3 partners33261_6681 partners33261_6686))))))

theorem coverRun33261 : (List.range' 33261 1).all checkCoverage=true :=
  cornerCoverage33261
set_option maxRecDepth 20000 in
private theorem partners33262_11053 : (List.range' 11053 6).all (neighborCheck 33262)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33262_11059 : (List.range' 11059 5).all (neighborCheck 33262)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33262_11064 : (List.range' 11064 1).all (neighborCheck 33262)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33262 : (List.range' 33262 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33262 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 6 6
    partners33262_11053
    (checked_append 11059 5 1 partners33262_11059 partners33262_11064)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33263 : (List.range' 33263 1).all checkCoverage=true := indexed_coverage_range 33263 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33262 : (List.range' 33262 2).all checkCoverage=true :=
  (checked_append 33262 1 1 cornerCoverage33262 cornerBlock33263)
theorem coverageStar61_14 (a : Nat) (lo : 33258≤a) (hi : a<33264) : checkCoverage a=true := by
  by_cases s33261 : a<33261
  ·
    by_cases s33259 : a<33259
    ·
      exact List.all_eq_true.mp coverRun33258 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33259 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33262 : a<33262
    ·
      exact List.all_eq_true.mp coverRun33261 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33262 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
