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
private theorem partners33693_6467 : (List.range' 6467 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6472 : (List.range' 6472 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6477 : (List.range' 6477 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6482 : (List.range' 6482 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6487 : (List.range' 6487 6).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6493 : (List.range' 6493 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6498 : (List.range' 6498 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6503 : (List.range' 6503 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6508 : (List.range' 6508 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6513 : (List.range' 6513 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6518 : (List.range' 6518 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6523 : (List.range' 6523 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6528 : (List.range' 6528 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6533 : (List.range' 6533 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6538 : (List.range' 6538 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6543 : (List.range' 6543 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6548 : (List.range' 6548 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6553 : (List.range' 6553 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6558 : (List.range' 6558 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6563 : (List.range' 6563 5).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33693_6568 : (List.range' 6568 2).all (neighborCheck 33693)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33693 : (List.range' 33693 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33693 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners33693_6467 partners33693_6472)
        (checked_append 6477 5 11
          partners33693_6477
          (checked_append 6482 5 6 partners33693_6482 partners33693_6487)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners33693_6493 partners33693_6498)
        (checked_append 6503 5 10
          partners33693_6503
          (checked_append 6508 5 5 partners33693_6508 partners33693_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33693_6518 partners33693_6523)
        (checked_append 6528 5 10
          partners33693_6528
          (checked_append 6533 5 5 partners33693_6533 partners33693_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33693_6543
          (checked_append 6548 5 5 partners33693_6548 partners33693_6553))
        (checked_append 6558 5 7
          partners33693_6558
          (checked_append 6563 5 2 partners33693_6563 partners33693_6568))))))

theorem coverRun33693 : (List.range' 33693 1).all checkCoverage=true :=
  cornerCoverage33693
set_option maxRecDepth 20000 in
private theorem cornerBlock33694 : (List.range' 33694 1).all checkCoverage=true := indexed_coverage_range 33694 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33695_7509 : (List.range' 7509 6).all (neighborCheck 33695)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33695_7515 : (List.range' 7515 5).all (neighborCheck 33695)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33695_7520 : (List.range' 7520 2).all (neighborCheck 33695)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33695 : (List.range' 33695 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33695 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 6 7
    partners33695_7509
    (checked_append 7515 5 2 partners33695_7515 partners33695_7520)))

theorem coverRun33694 : (List.range' 33694 2).all checkCoverage=true :=
  (checked_append 33694 1 1 cornerBlock33694 cornerCoverage33695)
set_option maxRecDepth 20000 in
private theorem partners33696_6467 : (List.range' 6467 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6472 : (List.range' 6472 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6477 : (List.range' 6477 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6482 : (List.range' 6482 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6487 : (List.range' 6487 6).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6493 : (List.range' 6493 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6498 : (List.range' 6498 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6503 : (List.range' 6503 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6508 : (List.range' 6508 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6513 : (List.range' 6513 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6518 : (List.range' 6518 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6523 : (List.range' 6523 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6528 : (List.range' 6528 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6533 : (List.range' 6533 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6538 : (List.range' 6538 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6543 : (List.range' 6543 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6548 : (List.range' 6548 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6553 : (List.range' 6553 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6558 : (List.range' 6558 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6563 : (List.range' 6563 5).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33696_6568 : (List.range' 6568 2).all (neighborCheck 33696)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33696 : (List.range' 33696 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33696 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners33696_6467 partners33696_6472)
        (checked_append 6477 5 11
          partners33696_6477
          (checked_append 6482 5 6 partners33696_6482 partners33696_6487)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners33696_6493 partners33696_6498)
        (checked_append 6503 5 10
          partners33696_6503
          (checked_append 6508 5 5 partners33696_6508 partners33696_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33696_6518 partners33696_6523)
        (checked_append 6528 5 10
          partners33696_6528
          (checked_append 6533 5 5 partners33696_6533 partners33696_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33696_6543
          (checked_append 6548 5 5 partners33696_6548 partners33696_6553))
        (checked_append 6558 5 7
          partners33696_6558
          (checked_append 6563 5 2 partners33696_6563 partners33696_6568))))))

theorem coverRun33696 : (List.range' 33696 1).all checkCoverage=true :=
  cornerCoverage33696
set_option maxRecDepth 20000 in
theorem coverRun33697 : (List.range' 33697 2).all checkCoverage=true := indexed_coverage_range 33697 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_13 (a : Nat) (lo : 33693≤a) (hi : a<33699) : checkCoverage a=true := by
  by_cases s33696 : a<33696
  ·
    by_cases s33694 : a<33694
    ·
      exact List.all_eq_true.mp coverRun33693 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33694 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33697 : a<33697
    ·
      exact List.all_eq_true.mp coverRun33696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33697 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
