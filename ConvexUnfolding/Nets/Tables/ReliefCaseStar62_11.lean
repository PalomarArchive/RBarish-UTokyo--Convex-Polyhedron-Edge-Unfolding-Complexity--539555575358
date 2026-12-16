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
private theorem partners33681_6467 : (List.range' 6467 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6472 : (List.range' 6472 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6477 : (List.range' 6477 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6482 : (List.range' 6482 6).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6488 : (List.range' 6488 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6493 : (List.range' 6493 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6498 : (List.range' 6498 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6503 : (List.range' 6503 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6508 : (List.range' 6508 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6513 : (List.range' 6513 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6518 : (List.range' 6518 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6523 : (List.range' 6523 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6528 : (List.range' 6528 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6533 : (List.range' 6533 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6538 : (List.range' 6538 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6543 : (List.range' 6543 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6548 : (List.range' 6548 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6553 : (List.range' 6553 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6558 : (List.range' 6558 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6563 : (List.range' 6563 5).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33681_6568 : (List.range' 6568 2).all (neighborCheck 33681)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33681 : (List.range' 33681 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33681 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners33681_6467 partners33681_6472)
        (checked_append 6477 5 11
          partners33681_6477
          (checked_append 6482 6 5 partners33681_6482 partners33681_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners33681_6493 partners33681_6498)
        (checked_append 6503 5 10
          partners33681_6503
          (checked_append 6508 5 5 partners33681_6508 partners33681_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33681_6518 partners33681_6523)
        (checked_append 6528 5 10
          partners33681_6528
          (checked_append 6533 5 5 partners33681_6533 partners33681_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33681_6543
          (checked_append 6548 5 5 partners33681_6548 partners33681_6553))
        (checked_append 6558 5 7
          partners33681_6558
          (checked_append 6563 5 2 partners33681_6563 partners33681_6568))))))

theorem coverRun33681 : (List.range' 33681 1).all checkCoverage=true :=
  cornerCoverage33681
set_option maxRecDepth 20000 in
private theorem partners33682_7692 : (List.range' 7692 6).all (neighborCheck 33682)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33682_7698 : (List.range' 7698 5).all (neighborCheck 33682)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33682_7703 : (List.range' 7703 5).all (neighborCheck 33682)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33682 : (List.range' 33682 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33682 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 6 10
    partners33682_7692
    (checked_append 7698 5 5 partners33682_7698 partners33682_7703)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33683 : (List.range' 33683 1).all checkCoverage=true := indexed_coverage_range 33683 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33682 : (List.range' 33682 2).all checkCoverage=true :=
  (checked_append 33682 1 1 cornerCoverage33682 cornerBlock33683)
set_option maxRecDepth 20000 in
private theorem partners33684_6467 : (List.range' 6467 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6472 : (List.range' 6472 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6477 : (List.range' 6477 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6482 : (List.range' 6482 6).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6488 : (List.range' 6488 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6493 : (List.range' 6493 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6498 : (List.range' 6498 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6503 : (List.range' 6503 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6508 : (List.range' 6508 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6513 : (List.range' 6513 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6518 : (List.range' 6518 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6523 : (List.range' 6523 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6528 : (List.range' 6528 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6533 : (List.range' 6533 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6538 : (List.range' 6538 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6543 : (List.range' 6543 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6548 : (List.range' 6548 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6553 : (List.range' 6553 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6558 : (List.range' 6558 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6563 : (List.range' 6563 5).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33684_6568 : (List.range' 6568 2).all (neighborCheck 33684)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33684 : (List.range' 33684 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33684 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners33684_6467 partners33684_6472)
        (checked_append 6477 5 11
          partners33684_6477
          (checked_append 6482 6 5 partners33684_6482 partners33684_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners33684_6493 partners33684_6498)
        (checked_append 6503 5 10
          partners33684_6503
          (checked_append 6508 5 5 partners33684_6508 partners33684_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33684_6518 partners33684_6523)
        (checked_append 6528 5 10
          partners33684_6528
          (checked_append 6533 5 5 partners33684_6533 partners33684_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33684_6543
          (checked_append 6548 5 5 partners33684_6548 partners33684_6553))
        (checked_append 6558 5 7
          partners33684_6558
          (checked_append 6563 5 2 partners33684_6563 partners33684_6568))))))

theorem coverRun33684 : (List.range' 33684 1).all checkCoverage=true :=
  cornerCoverage33684
set_option maxRecDepth 20000 in
private theorem partners33685_6989 : (List.range' 6989 6).all (neighborCheck 33685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33685_6995 : (List.range' 6995 5).all (neighborCheck 33685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33685_7000 : (List.range' 7000 5).all (neighborCheck 33685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33685_7005 : (List.range' 7005 5).all (neighborCheck 33685)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33685 : (List.range' 33685 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33685 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 6 5 partners33685_6989 partners33685_6995)
    (checked_append 7000 5 5 partners33685_7000 partners33685_7005)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33686 : (List.range' 33686 1).all checkCoverage=true := indexed_coverage_range 33686 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33685 : (List.range' 33685 2).all checkCoverage=true :=
  (checked_append 33685 1 1 cornerCoverage33685 cornerBlock33686)
theorem coverageStar62_11 (a : Nat) (lo : 33681≤a) (hi : a<33687) : checkCoverage a=true := by
  by_cases s33684 : a<33684
  ·
    by_cases s33682 : a<33682
    ·
      exact List.all_eq_true.mp coverRun33681 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33682 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33685 : a<33685
    ·
      exact List.all_eq_true.mp coverRun33684 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33685 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
