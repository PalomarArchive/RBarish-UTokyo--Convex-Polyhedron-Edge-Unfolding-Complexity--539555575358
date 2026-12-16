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
private theorem partners32382_6467 : (List.range' 6467 6).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6473 : (List.range' 6473 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6478 : (List.range' 6478 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6483 : (List.range' 6483 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6488 : (List.range' 6488 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6493 : (List.range' 6493 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6498 : (List.range' 6498 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6503 : (List.range' 6503 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6508 : (List.range' 6508 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6513 : (List.range' 6513 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6518 : (List.range' 6518 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6523 : (List.range' 6523 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6528 : (List.range' 6528 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6533 : (List.range' 6533 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6538 : (List.range' 6538 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6543 : (List.range' 6543 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6548 : (List.range' 6548 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6553 : (List.range' 6553 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6558 : (List.range' 6558 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6563 : (List.range' 6563 5).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32382_6568 : (List.range' 6568 2).all (neighborCheck 32382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32382 : (List.range' 32382 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32382 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 6 5 partners32382_6467 partners32382_6473)
        (checked_append 6478 5 10
          partners32382_6478
          (checked_append 6483 5 5 partners32382_6483 partners32382_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32382_6493 partners32382_6498)
        (checked_append 6503 5 10
          partners32382_6503
          (checked_append 6508 5 5 partners32382_6508 partners32382_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32382_6518 partners32382_6523)
        (checked_append 6528 5 10
          partners32382_6528
          (checked_append 6533 5 5 partners32382_6533 partners32382_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32382_6543
          (checked_append 6548 5 5 partners32382_6548 partners32382_6553))
        (checked_append 6558 5 7
          partners32382_6558
          (checked_append 6563 5 2 partners32382_6563 partners32382_6568))))))

theorem coverRun32382 : (List.range' 32382 1).all checkCoverage=true :=
  cornerCoverage32382
set_option maxRecDepth 20000 in
theorem coverRun32383 : (List.range' 32383 2).all checkCoverage=true := indexed_coverage_range 32383 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32385_6467 : (List.range' 6467 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6472 : (List.range' 6472 6).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6478 : (List.range' 6478 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6483 : (List.range' 6483 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6488 : (List.range' 6488 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6493 : (List.range' 6493 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6498 : (List.range' 6498 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6503 : (List.range' 6503 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6508 : (List.range' 6508 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6513 : (List.range' 6513 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6518 : (List.range' 6518 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6523 : (List.range' 6523 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6528 : (List.range' 6528 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6533 : (List.range' 6533 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6538 : (List.range' 6538 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6543 : (List.range' 6543 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6548 : (List.range' 6548 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6553 : (List.range' 6553 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6558 : (List.range' 6558 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6563 : (List.range' 6563 5).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32385_6568 : (List.range' 6568 2).all (neighborCheck 32385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32385 : (List.range' 32385 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32385 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 5 6 partners32385_6467 partners32385_6472)
        (checked_append 6478 5 10
          partners32385_6478
          (checked_append 6483 5 5 partners32385_6483 partners32385_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32385_6493 partners32385_6498)
        (checked_append 6503 5 10
          partners32385_6503
          (checked_append 6508 5 5 partners32385_6508 partners32385_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32385_6518 partners32385_6523)
        (checked_append 6528 5 10
          partners32385_6528
          (checked_append 6533 5 5 partners32385_6533 partners32385_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32385_6543
          (checked_append 6548 5 5 partners32385_6548 partners32385_6553))
        (checked_append 6558 5 7
          partners32385_6558
          (checked_append 6563 5 2 partners32385_6563 partners32385_6568))))))

theorem coverRun32385 : (List.range' 32385 1).all checkCoverage=true :=
  cornerCoverage32385
set_option maxRecDepth 20000 in
private theorem partners32386_10865 : (List.range' 10865 6).all (neighborCheck 32386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32386_10871 : (List.range' 10871 5).all (neighborCheck 32386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32386_10876 : (List.range' 10876 5).all (neighborCheck 32386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32386_10881 : (List.range' 10881 2).all (neighborCheck 32386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32386 : (List.range' 32386 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32386 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 6 5 partners32386_10865 partners32386_10871)
    (checked_append 10876 5 2 partners32386_10876 partners32386_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32387 : (List.range' 32387 1).all checkCoverage=true := indexed_coverage_range 32387 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32386 : (List.range' 32386 2).all checkCoverage=true :=
  (checked_append 32386 1 1 cornerCoverage32386 cornerBlock32387)
theorem coverageStar59_12 (a : Nat) (lo : 32382≤a) (hi : a<32388) : checkCoverage a=true := by
  by_cases s32385 : a<32385
  ·
    by_cases s32383 : a<32383
    ·
      exact List.all_eq_true.mp coverRun32382 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32383 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32386 : a<32386
    ·
      exact List.all_eq_true.mp coverRun32385 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32386 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
