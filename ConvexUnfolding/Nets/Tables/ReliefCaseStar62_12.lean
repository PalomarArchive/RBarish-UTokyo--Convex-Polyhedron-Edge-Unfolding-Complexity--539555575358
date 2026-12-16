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
private theorem partners33687_6467 : (List.range' 6467 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6472 : (List.range' 6472 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6477 : (List.range' 6477 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6482 : (List.range' 6482 6).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6488 : (List.range' 6488 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6493 : (List.range' 6493 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6498 : (List.range' 6498 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6503 : (List.range' 6503 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6508 : (List.range' 6508 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6513 : (List.range' 6513 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6518 : (List.range' 6518 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6523 : (List.range' 6523 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6528 : (List.range' 6528 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6533 : (List.range' 6533 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6538 : (List.range' 6538 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6543 : (List.range' 6543 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6548 : (List.range' 6548 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6553 : (List.range' 6553 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6558 : (List.range' 6558 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6563 : (List.range' 6563 5).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33687_6568 : (List.range' 6568 2).all (neighborCheck 33687)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33687 : (List.range' 33687 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33687 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners33687_6467 partners33687_6472)
        (checked_append 6477 5 11
          partners33687_6477
          (checked_append 6482 6 5 partners33687_6482 partners33687_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners33687_6493 partners33687_6498)
        (checked_append 6503 5 10
          partners33687_6503
          (checked_append 6508 5 5 partners33687_6508 partners33687_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33687_6518 partners33687_6523)
        (checked_append 6528 5 10
          partners33687_6528
          (checked_append 6533 5 5 partners33687_6533 partners33687_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33687_6543
          (checked_append 6548 5 5 partners33687_6548 partners33687_6553))
        (checked_append 6558 5 7
          partners33687_6558
          (checked_append 6563 5 2 partners33687_6563 partners33687_6568))))))

theorem coverRun33687 : (List.range' 33687 1).all checkCoverage=true :=
  cornerCoverage33687
set_option maxRecDepth 20000 in
theorem coverRun33688 : (List.range' 33688 2).all checkCoverage=true := indexed_coverage_range 33688 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33690_6467 : (List.range' 6467 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6472 : (List.range' 6472 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6477 : (List.range' 6477 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6482 : (List.range' 6482 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6487 : (List.range' 6487 6).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6493 : (List.range' 6493 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6498 : (List.range' 6498 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6503 : (List.range' 6503 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6508 : (List.range' 6508 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6513 : (List.range' 6513 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6518 : (List.range' 6518 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6523 : (List.range' 6523 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6528 : (List.range' 6528 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6533 : (List.range' 6533 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6538 : (List.range' 6538 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6543 : (List.range' 6543 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6548 : (List.range' 6548 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6553 : (List.range' 6553 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6558 : (List.range' 6558 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6563 : (List.range' 6563 5).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33690_6568 : (List.range' 6568 2).all (neighborCheck 33690)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33690 : (List.range' 33690 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33690 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners33690_6467 partners33690_6472)
        (checked_append 6477 5 11
          partners33690_6477
          (checked_append 6482 5 6 partners33690_6482 partners33690_6487)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners33690_6493 partners33690_6498)
        (checked_append 6503 5 10
          partners33690_6503
          (checked_append 6508 5 5 partners33690_6508 partners33690_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33690_6518 partners33690_6523)
        (checked_append 6528 5 10
          partners33690_6528
          (checked_append 6533 5 5 partners33690_6533 partners33690_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33690_6543
          (checked_append 6548 5 5 partners33690_6548 partners33690_6553))
        (checked_append 6558 5 7
          partners33690_6558
          (checked_append 6563 5 2 partners33690_6563 partners33690_6568))))))

theorem coverRun33690 : (List.range' 33690 1).all checkCoverage=true :=
  cornerCoverage33690
set_option maxRecDepth 20000 in
private theorem partners33691_7509 : (List.range' 7509 6).all (neighborCheck 33691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33691_7515 : (List.range' 7515 5).all (neighborCheck 33691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33691_7520 : (List.range' 7520 2).all (neighborCheck 33691)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33691 : (List.range' 33691 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33691 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 6 7
    partners33691_7509
    (checked_append 7515 5 2 partners33691_7515 partners33691_7520)))

theorem coverRun33691 : (List.range' 33691 1).all checkCoverage=true :=
  cornerCoverage33691
set_option maxRecDepth 20000 in
private theorem partners33692_7250 : (List.range' 7250 6).all (neighborCheck 33692)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33692_7256 : (List.range' 7256 5).all (neighborCheck 33692)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33692_7261 : (List.range' 7261 5).all (neighborCheck 33692)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33692_7266 : (List.range' 7266 2).all (neighborCheck 33692)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33692 : (List.range' 33692 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33692 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 6 5 partners33692_7250 partners33692_7256)
    (checked_append 7261 5 2 partners33692_7261 partners33692_7266)))

theorem coverRun33692 : (List.range' 33692 1).all checkCoverage=true :=
  cornerCoverage33692
theorem coverageStar62_12 (a : Nat) (lo : 33687≤a) (hi : a<33693) : checkCoverage a=true := by
  by_cases s33690 : a<33690
  ·
    by_cases s33688 : a<33688
    ·
      exact List.all_eq_true.mp coverRun33687 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33688 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33691 : a<33691
    ·
      exact List.all_eq_true.mp coverRun33690 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33692 : a<33692
      ·
        exact List.all_eq_true.mp coverRun33691 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
