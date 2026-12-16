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
private theorem partners32376_6467 : (List.range' 6467 6).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6473 : (List.range' 6473 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6478 : (List.range' 6478 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6483 : (List.range' 6483 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6488 : (List.range' 6488 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6493 : (List.range' 6493 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6498 : (List.range' 6498 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6503 : (List.range' 6503 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6508 : (List.range' 6508 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6513 : (List.range' 6513 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6518 : (List.range' 6518 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6523 : (List.range' 6523 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6528 : (List.range' 6528 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6533 : (List.range' 6533 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6538 : (List.range' 6538 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6543 : (List.range' 6543 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6548 : (List.range' 6548 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6553 : (List.range' 6553 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6558 : (List.range' 6558 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6563 : (List.range' 6563 5).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32376_6568 : (List.range' 6568 2).all (neighborCheck 32376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32376 : (List.range' 32376 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32376 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 6 5 partners32376_6467 partners32376_6473)
        (checked_append 6478 5 10
          partners32376_6478
          (checked_append 6483 5 5 partners32376_6483 partners32376_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32376_6493 partners32376_6498)
        (checked_append 6503 5 10
          partners32376_6503
          (checked_append 6508 5 5 partners32376_6508 partners32376_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32376_6518 partners32376_6523)
        (checked_append 6528 5 10
          partners32376_6528
          (checked_append 6533 5 5 partners32376_6533 partners32376_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32376_6543
          (checked_append 6548 5 5 partners32376_6548 partners32376_6553))
        (checked_append 6558 5 7
          partners32376_6558
          (checked_append 6563 5 2 partners32376_6563 partners32376_6568))))))

theorem coverRun32376 : (List.range' 32376 1).all checkCoverage=true :=
  cornerCoverage32376
set_option maxRecDepth 20000 in
private theorem partners32377_11065 : (List.range' 11065 6).all (neighborCheck 32377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32377_11071 : (List.range' 11071 5).all (neighborCheck 32377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32377_11076 : (List.range' 11076 1).all (neighborCheck 32377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32377 : (List.range' 32377 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32377 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 6 6
    partners32377_11065
    (checked_append 11071 5 1 partners32377_11071 partners32377_11076)))

theorem coverRun32377 : (List.range' 32377 1).all checkCoverage=true :=
  cornerCoverage32377
set_option maxRecDepth 20000 in
private theorem partners32378_10865 : (List.range' 10865 6).all (neighborCheck 32378)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32378_10871 : (List.range' 10871 5).all (neighborCheck 32378)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32378_10876 : (List.range' 10876 5).all (neighborCheck 32378)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32378_10881 : (List.range' 10881 2).all (neighborCheck 32378)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32378 : (List.range' 32378 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32378 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 6 5 partners32378_10865 partners32378_10871)
    (checked_append 10876 5 2 partners32378_10876 partners32378_10881)))

theorem coverRun32378 : (List.range' 32378 1).all checkCoverage=true :=
  cornerCoverage32378
set_option maxRecDepth 20000 in
private theorem partners32379_6467 : (List.range' 6467 6).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6473 : (List.range' 6473 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6478 : (List.range' 6478 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6483 : (List.range' 6483 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6488 : (List.range' 6488 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6493 : (List.range' 6493 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6498 : (List.range' 6498 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6503 : (List.range' 6503 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6508 : (List.range' 6508 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6513 : (List.range' 6513 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6518 : (List.range' 6518 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6523 : (List.range' 6523 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6528 : (List.range' 6528 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6533 : (List.range' 6533 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6538 : (List.range' 6538 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6543 : (List.range' 6543 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6548 : (List.range' 6548 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6553 : (List.range' 6553 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6558 : (List.range' 6558 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6563 : (List.range' 6563 5).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32379_6568 : (List.range' 6568 2).all (neighborCheck 32379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32379 : (List.range' 32379 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32379 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 6 5 partners32379_6467 partners32379_6473)
        (checked_append 6478 5 10
          partners32379_6478
          (checked_append 6483 5 5 partners32379_6483 partners32379_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32379_6493 partners32379_6498)
        (checked_append 6503 5 10
          partners32379_6503
          (checked_append 6508 5 5 partners32379_6508 partners32379_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32379_6518 partners32379_6523)
        (checked_append 6528 5 10
          partners32379_6528
          (checked_append 6533 5 5 partners32379_6533 partners32379_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32379_6543
          (checked_append 6548 5 5 partners32379_6548 partners32379_6553))
        (checked_append 6558 5 7
          partners32379_6558
          (checked_append 6563 5 2 partners32379_6563 partners32379_6568))))))

theorem coverRun32379 : (List.range' 32379 1).all checkCoverage=true :=
  cornerCoverage32379
set_option maxRecDepth 20000 in
theorem coverRun32380 : (List.range' 32380 2).all checkCoverage=true := indexed_coverage_range 32380 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar59_11 (a : Nat) (lo : 32376≤a) (hi : a<32382) : checkCoverage a=true := by
  by_cases s32378 : a<32378
  ·
    by_cases s32377 : a<32377
    ·
      exact List.all_eq_true.mp coverRun32376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32377 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32379 : a<32379
    ·
      exact List.all_eq_true.mp coverRun32378 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32380 : a<32380
      ·
        exact List.all_eq_true.mp coverRun32379 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
