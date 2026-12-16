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
private theorem partners33717_6467 : (List.range' 6467 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6472 : (List.range' 6472 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6477 : (List.range' 6477 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6482 : (List.range' 6482 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6487 : (List.range' 6487 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6492 : (List.range' 6492 6).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6498 : (List.range' 6498 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6503 : (List.range' 6503 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6508 : (List.range' 6508 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6513 : (List.range' 6513 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6518 : (List.range' 6518 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6523 : (List.range' 6523 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6528 : (List.range' 6528 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6533 : (List.range' 6533 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6538 : (List.range' 6538 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6543 : (List.range' 6543 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6548 : (List.range' 6548 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6553 : (List.range' 6553 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6558 : (List.range' 6558 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6563 : (List.range' 6563 5).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33717_6568 : (List.range' 6568 2).all (neighborCheck 33717)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33717 : (List.range' 33717 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33717 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 25 26
      (checked_append 6467 10 15
        (checked_append 6467 5 5 partners33717_6467 partners33717_6472)
        (checked_append 6477 5 10
          partners33717_6477
          (checked_append 6482 5 5 partners33717_6482 partners33717_6487)))
      (checked_append 6492 11 15
        (checked_append 6492 6 5 partners33717_6492 partners33717_6498)
        (checked_append 6503 5 10
          partners33717_6503
          (checked_append 6508 5 5 partners33717_6508 partners33717_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33717_6518 partners33717_6523)
        (checked_append 6528 5 10
          partners33717_6528
          (checked_append 6533 5 5 partners33717_6533 partners33717_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33717_6543
          (checked_append 6548 5 5 partners33717_6548 partners33717_6553))
        (checked_append 6558 5 7
          partners33717_6558
          (checked_append 6563 5 2 partners33717_6563 partners33717_6568))))))

theorem coverRun33717 : (List.range' 33717 1).all checkCoverage=true :=
  cornerCoverage33717
set_option maxRecDepth 20000 in
theorem coverRun33718 : (List.range' 33718 2).all checkCoverage=true := indexed_coverage_range 33718 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33720_6467 : (List.range' 6467 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6472 : (List.range' 6472 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6477 : (List.range' 6477 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6482 : (List.range' 6482 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6487 : (List.range' 6487 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6492 : (List.range' 6492 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6497 : (List.range' 6497 6).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6503 : (List.range' 6503 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6508 : (List.range' 6508 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6513 : (List.range' 6513 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6518 : (List.range' 6518 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6523 : (List.range' 6523 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6528 : (List.range' 6528 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6533 : (List.range' 6533 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6538 : (List.range' 6538 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6543 : (List.range' 6543 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6548 : (List.range' 6548 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6553 : (List.range' 6553 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6558 : (List.range' 6558 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6563 : (List.range' 6563 5).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33720_6568 : (List.range' 6568 2).all (neighborCheck 33720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33720 : (List.range' 33720 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33720 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 25 26
      (checked_append 6467 10 15
        (checked_append 6467 5 5 partners33720_6467 partners33720_6472)
        (checked_append 6477 5 10
          partners33720_6477
          (checked_append 6482 5 5 partners33720_6482 partners33720_6487)))
      (checked_append 6492 11 15
        (checked_append 6492 5 6 partners33720_6492 partners33720_6497)
        (checked_append 6503 5 10
          partners33720_6503
          (checked_append 6508 5 5 partners33720_6508 partners33720_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33720_6518 partners33720_6523)
        (checked_append 6528 5 10
          partners33720_6528
          (checked_append 6533 5 5 partners33720_6533 partners33720_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33720_6543
          (checked_append 6548 5 5 partners33720_6548 partners33720_6553))
        (checked_append 6558 5 7
          partners33720_6558
          (checked_append 6563 5 2 partners33720_6563 partners33720_6568))))))

theorem coverRun33720 : (List.range' 33720 1).all checkCoverage=true :=
  cornerCoverage33720
set_option maxRecDepth 20000 in
theorem coverRun33721 : (List.range' 33721 2).all checkCoverage=true := indexed_coverage_range 33721 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_17 (a : Nat) (lo : 33717≤a) (hi : a<33723) : checkCoverage a=true := by
  by_cases s33720 : a<33720
  ·
    by_cases s33718 : a<33718
    ·
      exact List.all_eq_true.mp coverRun33717 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33718 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33721 : a<33721
    ·
      exact List.all_eq_true.mp coverRun33720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33721 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
