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
private theorem partners32394_6467 : (List.range' 6467 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6472 : (List.range' 6472 6).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6478 : (List.range' 6478 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6483 : (List.range' 6483 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6488 : (List.range' 6488 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6493 : (List.range' 6493 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6498 : (List.range' 6498 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6503 : (List.range' 6503 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6508 : (List.range' 6508 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6513 : (List.range' 6513 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6518 : (List.range' 6518 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6523 : (List.range' 6523 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6528 : (List.range' 6528 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6533 : (List.range' 6533 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6538 : (List.range' 6538 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6543 : (List.range' 6543 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6548 : (List.range' 6548 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6553 : (List.range' 6553 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6558 : (List.range' 6558 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6563 : (List.range' 6563 5).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32394_6568 : (List.range' 6568 2).all (neighborCheck 32394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32394 : (List.range' 32394 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32394 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 5 6 partners32394_6467 partners32394_6472)
        (checked_append 6478 5 10
          partners32394_6478
          (checked_append 6483 5 5 partners32394_6483 partners32394_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32394_6493 partners32394_6498)
        (checked_append 6503 5 10
          partners32394_6503
          (checked_append 6508 5 5 partners32394_6508 partners32394_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32394_6518 partners32394_6523)
        (checked_append 6528 5 10
          partners32394_6528
          (checked_append 6533 5 5 partners32394_6533 partners32394_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32394_6543
          (checked_append 6548 5 5 partners32394_6548 partners32394_6553))
        (checked_append 6558 5 7
          partners32394_6558
          (checked_append 6563 5 2 partners32394_6563 partners32394_6568))))))

theorem coverRun32394 : (List.range' 32394 1).all checkCoverage=true :=
  cornerCoverage32394
set_option maxRecDepth 20000 in
private theorem cornerBlock32395 : (List.range' 32395 1).all checkCoverage=true := indexed_coverage_range 32395 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32396_10379 : (List.range' 10379 6).all (neighborCheck 32396)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32396_10385 : (List.range' 10385 5).all (neighborCheck 32396)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32396_10390 : (List.range' 10390 5).all (neighborCheck 32396)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32396_10395 : (List.range' 10395 5).all (neighborCheck 32396)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32396 : (List.range' 32396 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32396 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 6 5 partners32396_10379 partners32396_10385)
    (checked_append 10390 5 5 partners32396_10390 partners32396_10395)))

theorem coverRun32395 : (List.range' 32395 2).all checkCoverage=true :=
  (checked_append 32395 1 1 cornerBlock32395 cornerCoverage32396)
set_option maxRecDepth 20000 in
private theorem partners32397_6467 : (List.range' 6467 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6472 : (List.range' 6472 6).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6478 : (List.range' 6478 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6483 : (List.range' 6483 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6488 : (List.range' 6488 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6493 : (List.range' 6493 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6498 : (List.range' 6498 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6503 : (List.range' 6503 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6508 : (List.range' 6508 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6513 : (List.range' 6513 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6518 : (List.range' 6518 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6523 : (List.range' 6523 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6528 : (List.range' 6528 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6533 : (List.range' 6533 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6538 : (List.range' 6538 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6543 : (List.range' 6543 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6548 : (List.range' 6548 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6553 : (List.range' 6553 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6558 : (List.range' 6558 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6563 : (List.range' 6563 5).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32397_6568 : (List.range' 6568 2).all (neighborCheck 32397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32397 : (List.range' 32397 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32397 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 5 6 partners32397_6467 partners32397_6472)
        (checked_append 6478 5 10
          partners32397_6478
          (checked_append 6483 5 5 partners32397_6483 partners32397_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32397_6493 partners32397_6498)
        (checked_append 6503 5 10
          partners32397_6503
          (checked_append 6508 5 5 partners32397_6508 partners32397_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32397_6518 partners32397_6523)
        (checked_append 6528 5 10
          partners32397_6528
          (checked_append 6533 5 5 partners32397_6533 partners32397_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32397_6543
          (checked_append 6548 5 5 partners32397_6548 partners32397_6553))
        (checked_append 6558 5 7
          partners32397_6558
          (checked_append 6563 5 2 partners32397_6563 partners32397_6568))))))

theorem coverRun32397 : (List.range' 32397 1).all checkCoverage=true :=
  cornerCoverage32397
set_option maxRecDepth 20000 in
theorem coverRun32398 : (List.range' 32398 2).all checkCoverage=true := indexed_coverage_range 32398 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar59_14 (a : Nat) (lo : 32394≤a) (hi : a<32400) : checkCoverage a=true := by
  by_cases s32397 : a<32397
  ·
    by_cases s32395 : a<32395
    ·
      exact List.all_eq_true.mp coverRun32394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32395 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32398 : a<32398
    ·
      exact List.all_eq_true.mp coverRun32397 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
