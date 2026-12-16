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
theorem coverRun33421 : (List.range' 33421 5).all checkCoverage=true := indexed_coverage_range 33421 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33426 : (List.range' 33426 3).all checkCoverage=true := indexed_coverage_range 33426 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33429_10358 : (List.range' 10358 6).all (neighborCheck 33429)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33429_10364 : (List.range' 10364 5).all (neighborCheck 33429)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33429_10369 : (List.range' 10369 5).all (neighborCheck 33429)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33429_10374 : (List.range' 10374 5).all (neighborCheck 33429)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33429 : (List.range' 33429 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33429 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 6 5 partners33429_10358 partners33429_10364)
    (checked_append 10369 5 5 partners33429_10369 partners33429_10374)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33430 : (List.range' 33430 1).all checkCoverage=true := indexed_coverage_range 33430 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33429 : (List.range' 33429 2).all checkCoverage=true :=
  (checked_append 33429 1 1 cornerCoverage33429 cornerBlock33430)
set_option maxRecDepth 20000 in
private theorem cornerBlock33431 : (List.range' 33431 1).all checkCoverage=true := indexed_coverage_range 33431 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33432_10358 : (List.range' 10358 5).all (neighborCheck 33432)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33432_10363 : (List.range' 10363 6).all (neighborCheck 33432)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33432_10369 : (List.range' 10369 5).all (neighborCheck 33432)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33432_10374 : (List.range' 10374 5).all (neighborCheck 33432)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33432 : (List.range' 33432 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33432 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 5 6 partners33432_10358 partners33432_10363)
    (checked_append 10369 5 5 partners33432_10369 partners33432_10374)))

theorem coverRun33431 : (List.range' 33431 2).all checkCoverage=true :=
  (checked_append 33431 1 1 cornerBlock33431 cornerCoverage33432)
set_option maxRecDepth 20000 in
theorem coverRun33433 : (List.range' 33433 2).all checkCoverage=true := indexed_coverage_range 33433 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33435_10358 : (List.range' 10358 5).all (neighborCheck 33435)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33435_10363 : (List.range' 10363 6).all (neighborCheck 33435)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33435_10369 : (List.range' 10369 5).all (neighborCheck 33435)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33435_10374 : (List.range' 10374 5).all (neighborCheck 33435)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33435 : (List.range' 33435 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33435 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 5 6 partners33435_10358 partners33435_10363)
    (checked_append 10369 5 5 partners33435_10369 partners33435_10374)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33436 : (List.range' 33436 1).all checkCoverage=true := indexed_coverage_range 33436 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33435 : (List.range' 33435 2).all checkCoverage=true :=
  (checked_append 33435 1 1 cornerCoverage33435 cornerBlock33436)
set_option maxRecDepth 20000 in
private theorem partners33437_11242 : (List.range' 11242 6).all (neighborCheck 33437)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33437_11248 : (List.range' 11248 5).all (neighborCheck 33437)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33437_11253 : (List.range' 11253 2).all (neighborCheck 33437)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33437 : (List.range' 33437 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33437 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 6 7
    partners33437_11242
    (checked_append 11248 5 2 partners33437_11248 partners33437_11253)))

theorem coverRun33437 : (List.range' 33437 1).all checkCoverage=true :=
  cornerCoverage33437
set_option maxRecDepth 20000 in
private theorem partners33438_10358 : (List.range' 10358 5).all (neighborCheck 33438)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33438_10363 : (List.range' 10363 6).all (neighborCheck 33438)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33438_10369 : (List.range' 10369 5).all (neighborCheck 33438)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33438_10374 : (List.range' 10374 5).all (neighborCheck 33438)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33438 : (List.range' 33438 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33438 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 5 6 partners33438_10358 partners33438_10363)
    (checked_append 10369 5 5 partners33438_10369 partners33438_10374)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33439 : (List.range' 33439 1).all checkCoverage=true := indexed_coverage_range 33439 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33438 : (List.range' 33438 2).all checkCoverage=true :=
  (checked_append 33438 1 1 cornerCoverage33438 cornerBlock33439)
set_option maxRecDepth 20000 in
private theorem cornerBlock33440 : (List.range' 33440 1).all checkCoverage=true := indexed_coverage_range 33440 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33441_10358 : (List.range' 10358 5).all (neighborCheck 33441)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33441_10363 : (List.range' 10363 6).all (neighborCheck 33441)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33441_10369 : (List.range' 10369 5).all (neighborCheck 33441)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33441_10374 : (List.range' 10374 5).all (neighborCheck 33441)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33441 : (List.range' 33441 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33441 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 5 6 partners33441_10358 partners33441_10363)
    (checked_append 10369 5 5 partners33441_10369 partners33441_10374)))

theorem coverRun33440 : (List.range' 33440 2).all checkCoverage=true :=
  (checked_append 33440 1 1 cornerBlock33440 cornerCoverage33441)
set_option maxRecDepth 20000 in
private theorem partners33442_11242 : (List.range' 11242 6).all (neighborCheck 33442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33442_11248 : (List.range' 11248 5).all (neighborCheck 33442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33442_11253 : (List.range' 11253 2).all (neighborCheck 33442)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33442 : (List.range' 33442 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33442 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 6 7
    partners33442_11242
    (checked_append 11248 5 2 partners33442_11248 partners33442_11253)))

theorem coverRun33442 : (List.range' 33442 1).all checkCoverage=true :=
  cornerCoverage33442
set_option maxRecDepth 20000 in
private theorem partners33443_11619 : (List.range' 11619 6).all (neighborCheck 33443)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33443_11625 : (List.range' 11625 5).all (neighborCheck 33443)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33443_11630 : (List.range' 11630 5).all (neighborCheck 33443)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33443_11635 : (List.range' 11635 2).all (neighborCheck 33443)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33443 : (List.range' 33443 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33443 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 6 5 partners33443_11619 partners33443_11625)
    (checked_append 11630 5 2 partners33443_11630 partners33443_11635)))

theorem coverRun33443 : (List.range' 33443 1).all checkCoverage=true :=
  cornerCoverage33443
set_option maxRecDepth 20000 in
private theorem partners33444_10358 : (List.range' 10358 5).all (neighborCheck 33444)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33444_10363 : (List.range' 10363 6).all (neighborCheck 33444)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33444_10369 : (List.range' 10369 5).all (neighborCheck 33444)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33444_10374 : (List.range' 10374 5).all (neighborCheck 33444)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33444 : (List.range' 33444 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33444 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 5 6 partners33444_10358 partners33444_10363)
    (checked_append 10369 5 5 partners33444_10369 partners33444_10374)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33445 : (List.range' 33445 1).all checkCoverage=true := indexed_coverage_range 33445 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33444 : (List.range' 33444 2).all checkCoverage=true :=
  (checked_append 33444 1 1 cornerCoverage33444 cornerBlock33445)
set_option maxRecDepth 20000 in
theorem coverRun33446 : (List.range' 33446 1).all checkCoverage=true := indexed_coverage_range 33446 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33447_10358 : (List.range' 10358 5).all (neighborCheck 33447)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33447_10363 : (List.range' 10363 5).all (neighborCheck 33447)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33447_10368 : (List.range' 10368 6).all (neighborCheck 33447)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33447_10374 : (List.range' 10374 5).all (neighborCheck 33447)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33447 : (List.range' 33447 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33447 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 10 11
    (checked_append 10358 5 5 partners33447_10358 partners33447_10363)
    (checked_append 10368 6 5 partners33447_10368 partners33447_10374)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33448 : (List.range' 33448 1).all checkCoverage=true := indexed_coverage_range 33448 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33447 : (List.range' 33447 2).all checkCoverage=true :=
  (checked_append 33447 1 1 cornerCoverage33447 cornerBlock33448)
set_option maxRecDepth 20000 in
private theorem cornerBlock33449 : (List.range' 33449 1).all checkCoverage=true := indexed_coverage_range 33449 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33450_10358 : (List.range' 10358 5).all (neighborCheck 33450)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33450_10363 : (List.range' 10363 5).all (neighborCheck 33450)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33450_10368 : (List.range' 10368 6).all (neighborCheck 33450)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33450_10374 : (List.range' 10374 5).all (neighborCheck 33450)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33450 : (List.range' 33450 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33450 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 10 11
    (checked_append 10358 5 5 partners33450_10358 partners33450_10363)
    (checked_append 10368 6 5 partners33450_10368 partners33450_10374)))

theorem coverRun33449 : (List.range' 33449 2).all checkCoverage=true :=
  (checked_append 33449 1 1 cornerBlock33449 cornerCoverage33450)
set_option maxRecDepth 20000 in
theorem coverRun33451 : (List.range' 33451 2).all checkCoverage=true := indexed_coverage_range 33451 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33453_10358 : (List.range' 10358 5).all (neighborCheck 33453)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33453_10363 : (List.range' 10363 5).all (neighborCheck 33453)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33453_10368 : (List.range' 10368 6).all (neighborCheck 33453)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33453_10374 : (List.range' 10374 5).all (neighborCheck 33453)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33453 : (List.range' 33453 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33453 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 10 11
    (checked_append 10358 5 5 partners33453_10358 partners33453_10363)
    (checked_append 10368 6 5 partners33453_10368 partners33453_10374)))

theorem coverRun33453 : (List.range' 33453 1).all checkCoverage=true :=
  cornerCoverage33453
theorem coverageStar61_20 (a : Nat) (lo : 33421≤a) (hi : a<33454) : checkCoverage a=true := by
  by_cases s33440 : a<33440
  ·
    by_cases s33433 : a<33433
    ·
      by_cases s33429 : a<33429
      ·
        by_cases s33426 : a<33426
        ·
          exact List.all_eq_true.mp coverRun33421 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33426 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33431 : a<33431
        ·
          exact List.all_eq_true.mp coverRun33429 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33431 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33437 : a<33437
      ·
        by_cases s33435 : a<33435
        ·
          exact List.all_eq_true.mp coverRun33433 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33435 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33438 : a<33438
        ·
          exact List.all_eq_true.mp coverRun33437 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33438 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33446 : a<33446
    ·
      by_cases s33443 : a<33443
      ·
        by_cases s33442 : a<33442
        ·
          exact List.all_eq_true.mp coverRun33440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33444 : a<33444
        ·
          exact List.all_eq_true.mp coverRun33443 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33444 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33449 : a<33449
      ·
        by_cases s33447 : a<33447
        ·
          exact List.all_eq_true.mp coverRun33446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33447 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33451 : a<33451
        ·
          exact List.all_eq_true.mp coverRun33449 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33453 : a<33453
          ·
            exact List.all_eq_true.mp coverRun33451 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun33453 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
