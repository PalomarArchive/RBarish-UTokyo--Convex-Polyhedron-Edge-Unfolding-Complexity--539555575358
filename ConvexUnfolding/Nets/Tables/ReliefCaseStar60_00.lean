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
private theorem partners32400_6467 : (List.range' 6467 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6472 : (List.range' 6472 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6477 : (List.range' 6477 6).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6483 : (List.range' 6483 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6488 : (List.range' 6488 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6493 : (List.range' 6493 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6498 : (List.range' 6498 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6503 : (List.range' 6503 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6508 : (List.range' 6508 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6513 : (List.range' 6513 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6518 : (List.range' 6518 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6523 : (List.range' 6523 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6528 : (List.range' 6528 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6533 : (List.range' 6533 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6538 : (List.range' 6538 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6543 : (List.range' 6543 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6548 : (List.range' 6548 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6553 : (List.range' 6553 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6558 : (List.range' 6558 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6563 : (List.range' 6563 5).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32400_6568 : (List.range' 6568 2).all (neighborCheck 32400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32400 : (List.range' 32400 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32400 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners32400_6467 partners32400_6472)
        (checked_append 6477 6 10
          partners32400_6477
          (checked_append 6483 5 5 partners32400_6483 partners32400_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32400_6493 partners32400_6498)
        (checked_append 6503 5 10
          partners32400_6503
          (checked_append 6508 5 5 partners32400_6508 partners32400_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32400_6518 partners32400_6523)
        (checked_append 6528 5 10
          partners32400_6528
          (checked_append 6533 5 5 partners32400_6533 partners32400_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32400_6543
          (checked_append 6548 5 5 partners32400_6548 partners32400_6553))
        (checked_append 6558 5 7
          partners32400_6558
          (checked_append 6563 5 2 partners32400_6563 partners32400_6568))))))

theorem coverRun32400 : (List.range' 32400 1).all checkCoverage=true :=
  cornerCoverage32400
set_option maxRecDepth 20000 in
private theorem cornerBlock32401 : (List.range' 32401 1).all checkCoverage=true := indexed_coverage_range 32401 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32402_11065 : (List.range' 11065 6).all (neighborCheck 32402)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32402_11071 : (List.range' 11071 5).all (neighborCheck 32402)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32402_11076 : (List.range' 11076 1).all (neighborCheck 32402)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32402 : (List.range' 32402 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32402 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 6 6
    partners32402_11065
    (checked_append 11071 5 1 partners32402_11071 partners32402_11076)))

theorem coverRun32401 : (List.range' 32401 2).all checkCoverage=true :=
  (checked_append 32401 1 1 cornerBlock32401 cornerCoverage32402)
set_option maxRecDepth 20000 in
private theorem partners32403_6467 : (List.range' 6467 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6472 : (List.range' 6472 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6477 : (List.range' 6477 6).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6483 : (List.range' 6483 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6488 : (List.range' 6488 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6493 : (List.range' 6493 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6498 : (List.range' 6498 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6503 : (List.range' 6503 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6508 : (List.range' 6508 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6513 : (List.range' 6513 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6518 : (List.range' 6518 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6523 : (List.range' 6523 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6528 : (List.range' 6528 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6533 : (List.range' 6533 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6538 : (List.range' 6538 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6543 : (List.range' 6543 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6548 : (List.range' 6548 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6553 : (List.range' 6553 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6558 : (List.range' 6558 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6563 : (List.range' 6563 5).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32403_6568 : (List.range' 6568 2).all (neighborCheck 32403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32403 : (List.range' 32403 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32403 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners32403_6467 partners32403_6472)
        (checked_append 6477 6 10
          partners32403_6477
          (checked_append 6483 5 5 partners32403_6483 partners32403_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32403_6493 partners32403_6498)
        (checked_append 6503 5 10
          partners32403_6503
          (checked_append 6508 5 5 partners32403_6508 partners32403_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32403_6518 partners32403_6523)
        (checked_append 6528 5 10
          partners32403_6528
          (checked_append 6533 5 5 partners32403_6533 partners32403_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32403_6543
          (checked_append 6548 5 5 partners32403_6548 partners32403_6553))
        (checked_append 6558 5 7
          partners32403_6558
          (checked_append 6563 5 2 partners32403_6563 partners32403_6568))))))

theorem coverRun32403 : (List.range' 32403 1).all checkCoverage=true :=
  cornerCoverage32403
set_option maxRecDepth 20000 in
theorem coverRun32404 : (List.range' 32404 2).all checkCoverage=true := indexed_coverage_range 32404 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_0 (a : Nat) (lo : 32400≤a) (hi : a<32406) : checkCoverage a=true := by
  by_cases s32403 : a<32403
  ·
    by_cases s32401 : a<32401
    ·
      exact List.all_eq_true.mp coverRun32400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32401 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32404 : a<32404
    ·
      exact List.all_eq_true.mp coverRun32403 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32404 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
