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
theorem coverRun33583 : (List.range' 33583 9).all checkCoverage=true := indexed_coverage_range 33583 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33592 : (List.range' 33592 9).all checkCoverage=true := indexed_coverage_range 33592 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33601 : (List.range' 33601 9).all checkCoverage=true := indexed_coverage_range 33601 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33610 : (List.range' 33610 8).all checkCoverage=true := indexed_coverage_range 33610 8 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33618_9513 : (List.range' 9513 5).all (neighborCheck 33618)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33618_9518 : (List.range' 9518 5).all (neighborCheck 33618)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33618_9523 : (List.range' 9523 6).all (neighborCheck 33618)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33618_9529 : (List.range' 9529 3).all (neighborCheck 33618)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33618 : (List.range' 33618 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33618 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 10 9
    (checked_append 9513 5 5 partners33618_9513 partners33618_9518)
    (checked_append 9523 6 3 partners33618_9523 partners33618_9529)))

theorem coverRun33618 : (List.range' 33618 1).all checkCoverage=true :=
  cornerCoverage33618
set_option maxRecDepth 20000 in
private theorem partners33619_6570 : (List.range' 6570 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6575 : (List.range' 6575 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6580 : (List.range' 6580 6).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6586 : (List.range' 6586 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6591 : (List.range' 6591 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6596 : (List.range' 6596 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6601 : (List.range' 6601 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6606 : (List.range' 6606 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6611 : (List.range' 6611 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6616 : (List.range' 6616 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6621 : (List.range' 6621 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6626 : (List.range' 6626 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6631 : (List.range' 6631 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6636 : (List.range' 6636 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6641 : (List.range' 6641 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6646 : (List.range' 6646 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6651 : (List.range' 6651 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6656 : (List.range' 6656 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6661 : (List.range' 6661 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6666 : (List.range' 6666 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6671 : (List.range' 6671 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6676 : (List.range' 6676 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6681 : (List.range' 6681 5).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33619_6686 : (List.range' 6686 3).all (neighborCheck 33619)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33619 : (List.range' 33619 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33619 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 5 11
          partners33619_6570
          (checked_append 6575 5 6 partners33619_6575 partners33619_6580))
        (checked_append 6586 5 10
          partners33619_6586
          (checked_append 6591 5 5 partners33619_6591 partners33619_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33619_6601
          (checked_append 6606 5 5 partners33619_6606 partners33619_6611))
        (checked_append 6616 5 10
          partners33619_6616
          (checked_append 6621 5 5 partners33619_6621 partners33619_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33619_6631
          (checked_append 6636 5 5 partners33619_6636 partners33619_6641))
        (checked_append 6646 5 10
          partners33619_6646
          (checked_append 6651 5 5 partners33619_6651 partners33619_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33619_6661
          (checked_append 6666 5 5 partners33619_6666 partners33619_6671))
        (checked_append 6676 5 8
          partners33619_6676
          (checked_append 6681 5 3 partners33619_6681 partners33619_6686))))))

theorem coverRun33619 : (List.range' 33619 1).all checkCoverage=true :=
  cornerCoverage33619
set_option maxRecDepth 20000 in
private theorem cornerBlock33620 : (List.range' 33620 1).all checkCoverage=true := indexed_coverage_range 33620 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33621_9513 : (List.range' 9513 5).all (neighborCheck 33621)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33621_9518 : (List.range' 9518 5).all (neighborCheck 33621)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33621_9523 : (List.range' 9523 6).all (neighborCheck 33621)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33621_9529 : (List.range' 9529 3).all (neighborCheck 33621)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33621 : (List.range' 33621 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33621 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 10 9
    (checked_append 9513 5 5 partners33621_9513 partners33621_9518)
    (checked_append 9523 6 3 partners33621_9523 partners33621_9529)))

theorem coverRun33620 : (List.range' 33620 2).all checkCoverage=true :=
  (checked_append 33620 1 1 cornerBlock33620 cornerCoverage33621)
set_option maxRecDepth 20000 in
private theorem partners33622_7692 : (List.range' 7692 6).all (neighborCheck 33622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33622_7698 : (List.range' 7698 5).all (neighborCheck 33622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33622_7703 : (List.range' 7703 5).all (neighborCheck 33622)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33622 : (List.range' 33622 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33622 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 6 10
    partners33622_7692
    (checked_append 7698 5 5 partners33622_7698 partners33622_7703)))

theorem coverRun33622 : (List.range' 33622 1).all checkCoverage=true :=
  cornerCoverage33622
theorem coverageStar62_2 (a : Nat) (lo : 33583≤a) (hi : a<33623) : checkCoverage a=true := by
  by_cases s33618 : a<33618
  ·
    by_cases s33601 : a<33601
    ·
      by_cases s33592 : a<33592
      ·
        exact List.all_eq_true.mp coverRun33583 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33610 : a<33610
      ·
        exact List.all_eq_true.mp coverRun33601 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33610 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33620 : a<33620
    ·
      by_cases s33619 : a<33619
      ·
        exact List.all_eq_true.mp coverRun33618 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33619 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33622 : a<33622
      ·
        exact List.all_eq_true.mp coverRun33620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33622 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
