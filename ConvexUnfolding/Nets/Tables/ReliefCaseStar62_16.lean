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
private theorem partners33711_6467 : (List.range' 6467 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6472 : (List.range' 6472 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6477 : (List.range' 6477 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6482 : (List.range' 6482 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6487 : (List.range' 6487 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6492 : (List.range' 6492 6).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6498 : (List.range' 6498 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6503 : (List.range' 6503 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6508 : (List.range' 6508 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6513 : (List.range' 6513 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6518 : (List.range' 6518 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6523 : (List.range' 6523 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6528 : (List.range' 6528 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6533 : (List.range' 6533 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6538 : (List.range' 6538 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6543 : (List.range' 6543 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6548 : (List.range' 6548 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6553 : (List.range' 6553 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6558 : (List.range' 6558 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6563 : (List.range' 6563 5).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33711_6568 : (List.range' 6568 2).all (neighborCheck 33711)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33711 : (List.range' 33711 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33711 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 25 26
      (checked_append 6467 10 15
        (checked_append 6467 5 5 partners33711_6467 partners33711_6472)
        (checked_append 6477 5 10
          partners33711_6477
          (checked_append 6482 5 5 partners33711_6482 partners33711_6487)))
      (checked_append 6492 11 15
        (checked_append 6492 6 5 partners33711_6492 partners33711_6498)
        (checked_append 6503 5 10
          partners33711_6503
          (checked_append 6508 5 5 partners33711_6508 partners33711_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33711_6518 partners33711_6523)
        (checked_append 6528 5 10
          partners33711_6528
          (checked_append 6533 5 5 partners33711_6533 partners33711_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33711_6543
          (checked_append 6548 5 5 partners33711_6548 partners33711_6553))
        (checked_append 6558 5 7
          partners33711_6558
          (checked_append 6563 5 2 partners33711_6563 partners33711_6568))))))

theorem coverRun33711 : (List.range' 33711 1).all checkCoverage=true :=
  cornerCoverage33711
set_option maxRecDepth 20000 in
theorem coverRun33712 : (List.range' 33712 2).all checkCoverage=true := indexed_coverage_range 33712 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33714_6467 : (List.range' 6467 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6472 : (List.range' 6472 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6477 : (List.range' 6477 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6482 : (List.range' 6482 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6487 : (List.range' 6487 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6492 : (List.range' 6492 6).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6498 : (List.range' 6498 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6503 : (List.range' 6503 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6508 : (List.range' 6508 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6513 : (List.range' 6513 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6518 : (List.range' 6518 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6523 : (List.range' 6523 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6528 : (List.range' 6528 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6533 : (List.range' 6533 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6538 : (List.range' 6538 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6543 : (List.range' 6543 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6548 : (List.range' 6548 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6553 : (List.range' 6553 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6558 : (List.range' 6558 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6563 : (List.range' 6563 5).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33714_6568 : (List.range' 6568 2).all (neighborCheck 33714)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33714 : (List.range' 33714 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33714 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 25 26
      (checked_append 6467 10 15
        (checked_append 6467 5 5 partners33714_6467 partners33714_6472)
        (checked_append 6477 5 10
          partners33714_6477
          (checked_append 6482 5 5 partners33714_6482 partners33714_6487)))
      (checked_append 6492 11 15
        (checked_append 6492 6 5 partners33714_6492 partners33714_6498)
        (checked_append 6503 5 10
          partners33714_6503
          (checked_append 6508 5 5 partners33714_6508 partners33714_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33714_6518 partners33714_6523)
        (checked_append 6528 5 10
          partners33714_6528
          (checked_append 6533 5 5 partners33714_6533 partners33714_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33714_6543
          (checked_append 6548 5 5 partners33714_6548 partners33714_6553))
        (checked_append 6558 5 7
          partners33714_6558
          (checked_append 6563 5 2 partners33714_6563 partners33714_6568))))))

theorem coverRun33714 : (List.range' 33714 1).all checkCoverage=true :=
  cornerCoverage33714
set_option maxRecDepth 20000 in
theorem coverRun33715 : (List.range' 33715 2).all checkCoverage=true := indexed_coverage_range 33715 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_16 (a : Nat) (lo : 33711≤a) (hi : a<33717) : checkCoverage a=true := by
  by_cases s33714 : a<33714
  ·
    by_cases s33712 : a<33712
    ·
      exact List.all_eq_true.mp coverRun33711 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33715 : a<33715
    ·
      exact List.all_eq_true.mp coverRun33714 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33715 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
