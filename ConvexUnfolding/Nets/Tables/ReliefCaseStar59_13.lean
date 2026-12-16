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
private theorem partners32388_6467 : (List.range' 6467 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6472 : (List.range' 6472 6).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6478 : (List.range' 6478 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6483 : (List.range' 6483 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6488 : (List.range' 6488 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6493 : (List.range' 6493 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6498 : (List.range' 6498 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6503 : (List.range' 6503 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6508 : (List.range' 6508 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6513 : (List.range' 6513 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6518 : (List.range' 6518 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6523 : (List.range' 6523 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6528 : (List.range' 6528 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6533 : (List.range' 6533 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6538 : (List.range' 6538 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6543 : (List.range' 6543 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6548 : (List.range' 6548 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6553 : (List.range' 6553 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6558 : (List.range' 6558 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6563 : (List.range' 6563 5).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32388_6568 : (List.range' 6568 2).all (neighborCheck 32388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32388 : (List.range' 32388 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32388 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 5 6 partners32388_6467 partners32388_6472)
        (checked_append 6478 5 10
          partners32388_6478
          (checked_append 6483 5 5 partners32388_6483 partners32388_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32388_6493 partners32388_6498)
        (checked_append 6503 5 10
          partners32388_6503
          (checked_append 6508 5 5 partners32388_6508 partners32388_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32388_6518 partners32388_6523)
        (checked_append 6528 5 10
          partners32388_6528
          (checked_append 6533 5 5 partners32388_6533 partners32388_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32388_6543
          (checked_append 6548 5 5 partners32388_6548 partners32388_6553))
        (checked_append 6558 5 7
          partners32388_6558
          (checked_append 6563 5 2 partners32388_6563 partners32388_6568))))))

theorem coverRun32388 : (List.range' 32388 1).all checkCoverage=true :=
  cornerCoverage32388
set_option maxRecDepth 20000 in
theorem coverRun32389 : (List.range' 32389 2).all checkCoverage=true := indexed_coverage_range 32389 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32391_6467 : (List.range' 6467 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6472 : (List.range' 6472 6).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6478 : (List.range' 6478 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6483 : (List.range' 6483 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6488 : (List.range' 6488 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6493 : (List.range' 6493 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6498 : (List.range' 6498 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6503 : (List.range' 6503 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6508 : (List.range' 6508 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6513 : (List.range' 6513 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6518 : (List.range' 6518 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6523 : (List.range' 6523 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6528 : (List.range' 6528 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6533 : (List.range' 6533 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6538 : (List.range' 6538 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6543 : (List.range' 6543 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6548 : (List.range' 6548 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6553 : (List.range' 6553 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6558 : (List.range' 6558 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6563 : (List.range' 6563 5).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32391_6568 : (List.range' 6568 2).all (neighborCheck 32391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32391 : (List.range' 32391 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32391 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 5 6 partners32391_6467 partners32391_6472)
        (checked_append 6478 5 10
          partners32391_6478
          (checked_append 6483 5 5 partners32391_6483 partners32391_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32391_6493 partners32391_6498)
        (checked_append 6503 5 10
          partners32391_6503
          (checked_append 6508 5 5 partners32391_6508 partners32391_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32391_6518 partners32391_6523)
        (checked_append 6528 5 10
          partners32391_6528
          (checked_append 6533 5 5 partners32391_6533 partners32391_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32391_6543
          (checked_append 6548 5 5 partners32391_6548 partners32391_6553))
        (checked_append 6558 5 7
          partners32391_6558
          (checked_append 6563 5 2 partners32391_6563 partners32391_6568))))))

theorem coverRun32391 : (List.range' 32391 1).all checkCoverage=true :=
  cornerCoverage32391
set_option maxRecDepth 20000 in
private theorem partners32392_10379 : (List.range' 10379 6).all (neighborCheck 32392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32392_10385 : (List.range' 10385 5).all (neighborCheck 32392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32392_10390 : (List.range' 10390 5).all (neighborCheck 32392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32392_10395 : (List.range' 10395 5).all (neighborCheck 32392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32392 : (List.range' 32392 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32392 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 6 5 partners32392_10379 partners32392_10385)
    (checked_append 10390 5 5 partners32392_10390 partners32392_10395)))

theorem coverRun32392 : (List.range' 32392 1).all checkCoverage=true :=
  cornerCoverage32392
set_option maxRecDepth 20000 in
private theorem partners32393_11313 : (List.range' 11313 6).all (neighborCheck 32393)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32393_11319 : (List.range' 11319 5).all (neighborCheck 32393)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32393_11324 : (List.range' 11324 5).all (neighborCheck 32393)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32393 : (List.range' 32393 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32393 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 6 10
    partners32393_11313
    (checked_append 11319 5 5 partners32393_11319 partners32393_11324)))

theorem coverRun32393 : (List.range' 32393 1).all checkCoverage=true :=
  cornerCoverage32393
theorem coverageStar59_13 (a : Nat) (lo : 32388≤a) (hi : a<32394) : checkCoverage a=true := by
  by_cases s32391 : a<32391
  ·
    by_cases s32389 : a<32389
    ·
      exact List.all_eq_true.mp coverRun32388 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32389 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32392 : a<32392
    ·
      exact List.all_eq_true.mp coverRun32391 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32393 : a<32393
      ·
        exact List.all_eq_true.mp coverRun32392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32393 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
