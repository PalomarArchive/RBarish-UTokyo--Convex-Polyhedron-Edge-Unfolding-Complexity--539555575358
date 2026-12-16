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
private theorem partners33699_6467 : (List.range' 6467 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6472 : (List.range' 6472 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6477 : (List.range' 6477 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6482 : (List.range' 6482 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6487 : (List.range' 6487 6).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6493 : (List.range' 6493 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6498 : (List.range' 6498 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6503 : (List.range' 6503 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6508 : (List.range' 6508 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6513 : (List.range' 6513 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6518 : (List.range' 6518 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6523 : (List.range' 6523 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6528 : (List.range' 6528 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6533 : (List.range' 6533 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6538 : (List.range' 6538 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6543 : (List.range' 6543 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6548 : (List.range' 6548 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6553 : (List.range' 6553 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6558 : (List.range' 6558 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6563 : (List.range' 6563 5).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33699_6568 : (List.range' 6568 2).all (neighborCheck 33699)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33699 : (List.range' 33699 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33699 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners33699_6467 partners33699_6472)
        (checked_append 6477 5 11
          partners33699_6477
          (checked_append 6482 5 6 partners33699_6482 partners33699_6487)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners33699_6493 partners33699_6498)
        (checked_append 6503 5 10
          partners33699_6503
          (checked_append 6508 5 5 partners33699_6508 partners33699_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33699_6518 partners33699_6523)
        (checked_append 6528 5 10
          partners33699_6528
          (checked_append 6533 5 5 partners33699_6533 partners33699_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33699_6543
          (checked_append 6548 5 5 partners33699_6548 partners33699_6553))
        (checked_append 6558 5 7
          partners33699_6558
          (checked_append 6563 5 2 partners33699_6563 partners33699_6568))))))

theorem coverRun33699 : (List.range' 33699 1).all checkCoverage=true :=
  cornerCoverage33699
set_option maxRecDepth 20000 in
private theorem partners33700_7250 : (List.range' 7250 6).all (neighborCheck 33700)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33700_7256 : (List.range' 7256 5).all (neighborCheck 33700)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33700_7261 : (List.range' 7261 5).all (neighborCheck 33700)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33700_7266 : (List.range' 7266 2).all (neighborCheck 33700)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33700 : (List.range' 33700 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33700 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 6 5 partners33700_7250 partners33700_7256)
    (checked_append 7261 5 2 partners33700_7261 partners33700_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33701 : (List.range' 33701 1).all checkCoverage=true := indexed_coverage_range 33701 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33700 : (List.range' 33700 2).all checkCoverage=true :=
  (checked_append 33700 1 1 cornerCoverage33700 cornerBlock33701)
set_option maxRecDepth 20000 in
private theorem partners33702_6467 : (List.range' 6467 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6472 : (List.range' 6472 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6477 : (List.range' 6477 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6482 : (List.range' 6482 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6487 : (List.range' 6487 6).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6493 : (List.range' 6493 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6498 : (List.range' 6498 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6503 : (List.range' 6503 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6508 : (List.range' 6508 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6513 : (List.range' 6513 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6518 : (List.range' 6518 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6523 : (List.range' 6523 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6528 : (List.range' 6528 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6533 : (List.range' 6533 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6538 : (List.range' 6538 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6543 : (List.range' 6543 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6548 : (List.range' 6548 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6553 : (List.range' 6553 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6558 : (List.range' 6558 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6563 : (List.range' 6563 5).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33702_6568 : (List.range' 6568 2).all (neighborCheck 33702)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33702 : (List.range' 33702 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33702 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners33702_6467 partners33702_6472)
        (checked_append 6477 5 11
          partners33702_6477
          (checked_append 6482 5 6 partners33702_6482 partners33702_6487)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners33702_6493 partners33702_6498)
        (checked_append 6503 5 10
          partners33702_6503
          (checked_append 6508 5 5 partners33702_6508 partners33702_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners33702_6518 partners33702_6523)
        (checked_append 6528 5 10
          partners33702_6528
          (checked_append 6533 5 5 partners33702_6533 partners33702_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners33702_6543
          (checked_append 6548 5 5 partners33702_6548 partners33702_6553))
        (checked_append 6558 5 7
          partners33702_6558
          (checked_append 6563 5 2 partners33702_6563 partners33702_6568))))))

theorem coverRun33702 : (List.range' 33702 1).all checkCoverage=true :=
  cornerCoverage33702
set_option maxRecDepth 20000 in
theorem coverRun33703 : (List.range' 33703 1).all checkCoverage=true := indexed_coverage_range 33703 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33704_6989 : (List.range' 6989 6).all (neighborCheck 33704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33704_6995 : (List.range' 6995 5).all (neighborCheck 33704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33704_7000 : (List.range' 7000 5).all (neighborCheck 33704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33704_7005 : (List.range' 7005 5).all (neighborCheck 33704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33704 : (List.range' 33704 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33704 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 6 5 partners33704_6989 partners33704_6995)
    (checked_append 7000 5 5 partners33704_7000 partners33704_7005)))

theorem coverRun33704 : (List.range' 33704 1).all checkCoverage=true :=
  cornerCoverage33704
theorem coverageStar62_14 (a : Nat) (lo : 33699≤a) (hi : a<33705) : checkCoverage a=true := by
  by_cases s33702 : a<33702
  ·
    by_cases s33700 : a<33700
    ·
      exact List.all_eq_true.mp coverRun33699 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33703 : a<33703
    ·
      exact List.all_eq_true.mp coverRun33702 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33704 : a<33704
      ·
        exact List.all_eq_true.mp coverRun33703 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
