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
private theorem partners33705_6467 : (List.range' 6467 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6472 : (List.range' 6472 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6477 : (List.range' 6477 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6482 : (List.range' 6482 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6487 : (List.range' 6487 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6492 : (List.range' 6492 6).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6498 : (List.range' 6498 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6503 : (List.range' 6503 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6508 : (List.range' 6508 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6513 : (List.range' 6513 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6518 : (List.range' 6518 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6523 : (List.range' 6523 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6528 : (List.range' 6528 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6533 : (List.range' 6533 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6538 : (List.range' 6538 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6543 : (List.range' 6543 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6548 : (List.range' 6548 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6553 : (List.range' 6553 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6558 : (List.range' 6558 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6563 : (List.range' 6563 5).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33705_6568 : (List.range' 6568 2).all (neighborCheck 33705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33705 : (List.range' 33705 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33705 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 25 26
      (checked_append 6467 10 15
        (checked_append 6467 5 5 partners33705_6467 partners33705_6472)
        (checked_append 6477 5 10
          partners33705_6477
          (checked_append 6482 5 5 partners33705_6482 partners33705_6487)))
      (checked_append 6492 11 15
        (checked_append 6492 6 5 partners33705_6492 partners33705_6498)
        (checked_append 6503 5 10
          partners33705_6503
          (checked_append 6508 5 5 partners33705_6508 partners33705_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33705_6518 partners33705_6523)
        (checked_append 6528 5 10
          partners33705_6528
          (checked_append 6533 5 5 partners33705_6533 partners33705_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33705_6543
          (checked_append 6548 5 5 partners33705_6548 partners33705_6553))
        (checked_append 6558 5 7
          partners33705_6558
          (checked_append 6563 5 2 partners33705_6563 partners33705_6568))))))

theorem coverRun33705 : (List.range' 33705 1).all checkCoverage=true :=
  cornerCoverage33705
set_option maxRecDepth 20000 in
theorem coverRun33706 : (List.range' 33706 2).all checkCoverage=true := indexed_coverage_range 33706 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33708_6467 : (List.range' 6467 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6472 : (List.range' 6472 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6477 : (List.range' 6477 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6482 : (List.range' 6482 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6487 : (List.range' 6487 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6492 : (List.range' 6492 6).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6498 : (List.range' 6498 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6503 : (List.range' 6503 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6508 : (List.range' 6508 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6513 : (List.range' 6513 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6518 : (List.range' 6518 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6523 : (List.range' 6523 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6528 : (List.range' 6528 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6533 : (List.range' 6533 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6538 : (List.range' 6538 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6543 : (List.range' 6543 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6548 : (List.range' 6548 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6553 : (List.range' 6553 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6558 : (List.range' 6558 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6563 : (List.range' 6563 5).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33708_6568 : (List.range' 6568 2).all (neighborCheck 33708)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33708 : (List.range' 33708 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33708 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 25 26
      (checked_append 6467 10 15
        (checked_append 6467 5 5 partners33708_6467 partners33708_6472)
        (checked_append 6477 5 10
          partners33708_6477
          (checked_append 6482 5 5 partners33708_6482 partners33708_6487)))
      (checked_append 6492 11 15
        (checked_append 6492 6 5 partners33708_6492 partners33708_6498)
        (checked_append 6503 5 10
          partners33708_6503
          (checked_append 6508 5 5 partners33708_6508 partners33708_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33708_6518 partners33708_6523)
        (checked_append 6528 5 10
          partners33708_6528
          (checked_append 6533 5 5 partners33708_6533 partners33708_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33708_6543
          (checked_append 6548 5 5 partners33708_6548 partners33708_6553))
        (checked_append 6558 5 7
          partners33708_6558
          (checked_append 6563 5 2 partners33708_6563 partners33708_6568))))))

theorem coverRun33708 : (List.range' 33708 1).all checkCoverage=true :=
  cornerCoverage33708
set_option maxRecDepth 20000 in
theorem coverRun33709 : (List.range' 33709 2).all checkCoverage=true := indexed_coverage_range 33709 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_15 (a : Nat) (lo : 33705≤a) (hi : a<33711) : checkCoverage a=true := by
  by_cases s33708 : a<33708
  ·
    by_cases s33706 : a<33706
    ·
      exact List.all_eq_true.mp coverRun33705 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33709 : a<33709
    ·
      exact List.all_eq_true.mp coverRun33708 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33709 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
