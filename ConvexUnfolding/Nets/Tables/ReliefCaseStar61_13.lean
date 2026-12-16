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
private theorem partners33252_6570 : (List.range' 6570 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6575 : (List.range' 6575 6).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6581 : (List.range' 6581 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6586 : (List.range' 6586 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6591 : (List.range' 6591 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6596 : (List.range' 6596 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6601 : (List.range' 6601 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6606 : (List.range' 6606 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6611 : (List.range' 6611 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6616 : (List.range' 6616 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6621 : (List.range' 6621 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6626 : (List.range' 6626 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6631 : (List.range' 6631 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6636 : (List.range' 6636 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6641 : (List.range' 6641 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6646 : (List.range' 6646 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6651 : (List.range' 6651 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6656 : (List.range' 6656 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6661 : (List.range' 6661 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6666 : (List.range' 6666 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6671 : (List.range' 6671 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6676 : (List.range' 6676 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6681 : (List.range' 6681 5).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33252_6686 : (List.range' 6686 3).all (neighborCheck 33252)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33252 : (List.range' 33252 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33252 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 5 11
          partners33252_6570
          (checked_append 6575 6 5 partners33252_6575 partners33252_6581))
        (checked_append 6586 5 10
          partners33252_6586
          (checked_append 6591 5 5 partners33252_6591 partners33252_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33252_6601
          (checked_append 6606 5 5 partners33252_6606 partners33252_6611))
        (checked_append 6616 5 10
          partners33252_6616
          (checked_append 6621 5 5 partners33252_6621 partners33252_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33252_6631
          (checked_append 6636 5 5 partners33252_6636 partners33252_6641))
        (checked_append 6646 5 10
          partners33252_6646
          (checked_append 6651 5 5 partners33252_6651 partners33252_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33252_6661
          (checked_append 6666 5 5 partners33252_6666 partners33252_6671))
        (checked_append 6676 5 8
          partners33252_6676
          (checked_append 6681 5 3 partners33252_6681 partners33252_6686))))))

theorem coverRun33252 : (List.range' 33252 1).all checkCoverage=true :=
  cornerCoverage33252
set_option maxRecDepth 20000 in
private theorem partners33253_11297 : (List.range' 11297 6).all (neighborCheck 33253)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33253_11303 : (List.range' 11303 5).all (neighborCheck 33253)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33253_11308 : (List.range' 11308 5).all (neighborCheck 33253)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33253 : (List.range' 33253 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33253 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 6 10
    partners33253_11297
    (checked_append 11303 5 5 partners33253_11303 partners33253_11308)))

theorem coverRun33253 : (List.range' 33253 1).all checkCoverage=true :=
  cornerCoverage33253
set_option maxRecDepth 20000 in
private theorem partners33254_10358 : (List.range' 10358 6).all (neighborCheck 33254)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33254_10364 : (List.range' 10364 5).all (neighborCheck 33254)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33254_10369 : (List.range' 10369 5).all (neighborCheck 33254)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33254_10374 : (List.range' 10374 5).all (neighborCheck 33254)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33254 : (List.range' 33254 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33254 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 6 5 partners33254_10358 partners33254_10364)
    (checked_append 10369 5 5 partners33254_10369 partners33254_10374)))

theorem coverRun33254 : (List.range' 33254 1).all checkCoverage=true :=
  cornerCoverage33254
set_option maxRecDepth 20000 in
private theorem partners33255_6570 : (List.range' 6570 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6575 : (List.range' 6575 6).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6581 : (List.range' 6581 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6586 : (List.range' 6586 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6591 : (List.range' 6591 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6596 : (List.range' 6596 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6601 : (List.range' 6601 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6606 : (List.range' 6606 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6611 : (List.range' 6611 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6616 : (List.range' 6616 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6621 : (List.range' 6621 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6626 : (List.range' 6626 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6631 : (List.range' 6631 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6636 : (List.range' 6636 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6641 : (List.range' 6641 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6646 : (List.range' 6646 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6651 : (List.range' 6651 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6656 : (List.range' 6656 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6661 : (List.range' 6661 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6666 : (List.range' 6666 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6671 : (List.range' 6671 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6676 : (List.range' 6676 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6681 : (List.range' 6681 5).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33255_6686 : (List.range' 6686 3).all (neighborCheck 33255)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33255 : (List.range' 33255 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33255 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 5 11
          partners33255_6570
          (checked_append 6575 6 5 partners33255_6575 partners33255_6581))
        (checked_append 6586 5 10
          partners33255_6586
          (checked_append 6591 5 5 partners33255_6591 partners33255_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33255_6601
          (checked_append 6606 5 5 partners33255_6606 partners33255_6611))
        (checked_append 6616 5 10
          partners33255_6616
          (checked_append 6621 5 5 partners33255_6621 partners33255_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33255_6631
          (checked_append 6636 5 5 partners33255_6636 partners33255_6641))
        (checked_append 6646 5 10
          partners33255_6646
          (checked_append 6651 5 5 partners33255_6651 partners33255_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33255_6661
          (checked_append 6666 5 5 partners33255_6666 partners33255_6671))
        (checked_append 6676 5 8
          partners33255_6676
          (checked_append 6681 5 3 partners33255_6681 partners33255_6686))))))

theorem coverRun33255 : (List.range' 33255 1).all checkCoverage=true :=
  cornerCoverage33255
set_option maxRecDepth 20000 in
private theorem partners33256_10358 : (List.range' 10358 6).all (neighborCheck 33256)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33256_10364 : (List.range' 10364 5).all (neighborCheck 33256)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33256_10369 : (List.range' 10369 5).all (neighborCheck 33256)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33256_10374 : (List.range' 10374 5).all (neighborCheck 33256)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33256 : (List.range' 33256 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33256 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 6 5 partners33256_10358 partners33256_10364)
    (checked_append 10369 5 5 partners33256_10369 partners33256_10374)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33257 : (List.range' 33257 1).all checkCoverage=true := indexed_coverage_range 33257 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33256 : (List.range' 33256 2).all checkCoverage=true :=
  (checked_append 33256 1 1 cornerCoverage33256 cornerBlock33257)
theorem coverageStar61_13 (a : Nat) (lo : 33252≤a) (hi : a<33258) : checkCoverage a=true := by
  by_cases s33254 : a<33254
  ·
    by_cases s33253 : a<33253
    ·
      exact List.all_eq_true.mp coverRun33252 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33253 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33255 : a<33255
    ·
      exact List.all_eq_true.mp coverRun33254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33256 : a<33256
      ·
        exact List.all_eq_true.mp coverRun33255 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
