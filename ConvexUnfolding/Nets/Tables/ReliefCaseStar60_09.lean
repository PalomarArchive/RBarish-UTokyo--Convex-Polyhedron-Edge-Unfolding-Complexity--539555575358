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
private theorem partners32460_11313 : (List.range' 11313 5).all (neighborCheck 32460)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32460_11318 : (List.range' 11318 6).all (neighborCheck 32460)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32460_11324 : (List.range' 11324 5).all (neighborCheck 32460)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32460 : (List.range' 32460 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32460 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 5 11
    partners32460_11313
    (checked_append 11318 6 5 partners32460_11318 partners32460_11324)))

set_option maxRecDepth 20000 in
private theorem partners32461_11255 : (List.range' 11255 6).all (neighborCheck 32461)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32461_11261 : (List.range' 11261 5).all (neighborCheck 32461)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32461_11266 : (List.range' 11266 2).all (neighborCheck 32461)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32461 : (List.range' 32461 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32461 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 6 7
    partners32461_11255
    (checked_append 11261 5 2 partners32461_11261 partners32461_11266)))

theorem coverRun32460 : (List.range' 32460 2).all checkCoverage=true :=
  (checked_append 32460 1 1 cornerCoverage32460 cornerCoverage32461)
set_option maxRecDepth 20000 in
private theorem cornerBlock32462 : (List.range' 32462 1).all checkCoverage=true := indexed_coverage_range 32462 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32463_11313 : (List.range' 11313 5).all (neighborCheck 32463)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32463_11318 : (List.range' 11318 6).all (neighborCheck 32463)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32463_11324 : (List.range' 11324 5).all (neighborCheck 32463)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32463 : (List.range' 32463 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32463 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 5 11
    partners32463_11313
    (checked_append 11318 6 5 partners32463_11318 partners32463_11324)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32464 : (List.range' 32464 1).all checkCoverage=true := indexed_coverage_range 32464 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32462 : (List.range' 32462 3).all checkCoverage=true :=
  (checked_append 32462 1 2
    cornerBlock32462
    (checked_append 32463 1 1 cornerCoverage32463 cornerBlock32464))
set_option maxRecDepth 20000 in
private theorem cornerBlock32465 : (List.range' 32465 1).all checkCoverage=true := indexed_coverage_range 32465 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32466_11313 : (List.range' 11313 5).all (neighborCheck 32466)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32466_11318 : (List.range' 11318 6).all (neighborCheck 32466)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32466_11324 : (List.range' 11324 5).all (neighborCheck 32466)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32466 : (List.range' 32466 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32466 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 5 11
    partners32466_11313
    (checked_append 11318 6 5 partners32466_11318 partners32466_11324)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32467 : (List.range' 32467 2).all checkCoverage=true := indexed_coverage_range 32467 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32465 : (List.range' 32465 4).all checkCoverage=true :=
  (checked_append 32465 1 3
    cornerBlock32465
    (checked_append 32466 1 2 cornerCoverage32466 cornerBlock32467))
set_option maxRecDepth 20000 in
private theorem partners32469_11313 : (List.range' 11313 5).all (neighborCheck 32469)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32469_11318 : (List.range' 11318 6).all (neighborCheck 32469)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32469_11324 : (List.range' 11324 5).all (neighborCheck 32469)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32469 : (List.range' 32469 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32469 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 5 11
    partners32469_11313
    (checked_append 11318 6 5 partners32469_11318 partners32469_11324)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32470 : (List.range' 32470 1).all checkCoverage=true := indexed_coverage_range 32470 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32469 : (List.range' 32469 2).all checkCoverage=true :=
  (checked_append 32469 1 1 cornerCoverage32469 cornerBlock32470)
set_option maxRecDepth 20000 in
private theorem partners32471_11255 : (List.range' 11255 6).all (neighborCheck 32471)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32471_11261 : (List.range' 11261 5).all (neighborCheck 32471)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32471_11266 : (List.range' 11266 2).all (neighborCheck 32471)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32471 : (List.range' 32471 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32471 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 6 7
    partners32471_11255
    (checked_append 11261 5 2 partners32471_11261 partners32471_11266)))

set_option maxRecDepth 20000 in
private theorem partners32472_11313 : (List.range' 11313 5).all (neighborCheck 32472)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32472_11318 : (List.range' 11318 5).all (neighborCheck 32472)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32472_11323 : (List.range' 11323 6).all (neighborCheck 32472)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32472 : (List.range' 32472 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32472 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 5 11
    partners32472_11313
    (checked_append 11318 5 6 partners32472_11318 partners32472_11323)))

theorem coverRun32471 : (List.range' 32471 2).all checkCoverage=true :=
  (checked_append 32471 1 1 cornerCoverage32471 cornerCoverage32472)
set_option maxRecDepth 20000 in
private theorem cornerBlock32473 : (List.range' 32473 2).all checkCoverage=true := indexed_coverage_range 32473 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32475_11313 : (List.range' 11313 5).all (neighborCheck 32475)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32475_11318 : (List.range' 11318 5).all (neighborCheck 32475)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32475_11323 : (List.range' 11323 6).all (neighborCheck 32475)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32475 : (List.range' 32475 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32475 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 5 11
    partners32475_11313
    (checked_append 11318 5 6 partners32475_11318 partners32475_11323)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32476 : (List.range' 32476 1).all checkCoverage=true := indexed_coverage_range 32476 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32473 : (List.range' 32473 4).all checkCoverage=true :=
  (checked_append 32473 2 2
    cornerBlock32473
    (checked_append 32475 1 1 cornerCoverage32475 cornerBlock32476))
set_option maxRecDepth 20000 in
private theorem cornerBlock32477 : (List.range' 32477 1).all checkCoverage=true := indexed_coverage_range 32477 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32478_11313 : (List.range' 11313 5).all (neighborCheck 32478)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32478_11318 : (List.range' 11318 5).all (neighborCheck 32478)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32478_11323 : (List.range' 11323 6).all (neighborCheck 32478)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32478 : (List.range' 32478 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32478 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 5 11
    partners32478_11313
    (checked_append 11318 5 6 partners32478_11318 partners32478_11323)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32479 : (List.range' 32479 2).all checkCoverage=true := indexed_coverage_range 32479 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32477 : (List.range' 32477 4).all checkCoverage=true :=
  (checked_append 32477 1 3
    cornerBlock32477
    (checked_append 32478 1 2 cornerCoverage32478 cornerBlock32479))
set_option maxRecDepth 20000 in
private theorem partners32481_11313 : (List.range' 11313 5).all (neighborCheck 32481)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32481_11318 : (List.range' 11318 5).all (neighborCheck 32481)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32481_11323 : (List.range' 11323 6).all (neighborCheck 32481)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32481 : (List.range' 32481 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32481 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 5 11
    partners32481_11313
    (checked_append 11318 5 6 partners32481_11318 partners32481_11323)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32482 : (List.range' 32482 2).all checkCoverage=true := indexed_coverage_range 32482 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32481 : (List.range' 32481 3).all checkCoverage=true :=
  (checked_append 32481 1 2 cornerCoverage32481 cornerBlock32482)
set_option maxRecDepth 20000 in
private theorem partners32484_11313 : (List.range' 11313 5).all (neighborCheck 32484)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32484_11318 : (List.range' 11318 5).all (neighborCheck 32484)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32484_11323 : (List.range' 11323 6).all (neighborCheck 32484)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32484 : (List.range' 32484 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32484 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 5 11
    partners32484_11313
    (checked_append 11318 5 6 partners32484_11318 partners32484_11323)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32485 : (List.range' 32485 2).all checkCoverage=true := indexed_coverage_range 32485 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32484 : (List.range' 32484 3).all checkCoverage=true :=
  (checked_append 32484 1 2 cornerCoverage32484 cornerBlock32485)
set_option maxRecDepth 20000 in
private theorem partners32487_11065 : (List.range' 11065 6).all (neighborCheck 32487)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32487_11071 : (List.range' 11071 5).all (neighborCheck 32487)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32487_11076 : (List.range' 11076 1).all (neighborCheck 32487)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32487 : (List.range' 32487 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32487 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 6 6
    partners32487_11065
    (checked_append 11071 5 1 partners32487_11071 partners32487_11076)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32488 : (List.range' 32488 2).all checkCoverage=true := indexed_coverage_range 32488 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32487 : (List.range' 32487 3).all checkCoverage=true :=
  (checked_append 32487 1 2 cornerCoverage32487 cornerBlock32488)
set_option maxRecDepth 20000 in
private theorem partners32490_11065 : (List.range' 11065 5).all (neighborCheck 32490)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32490_11070 : (List.range' 11070 6).all (neighborCheck 32490)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32490_11076 : (List.range' 11076 1).all (neighborCheck 32490)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32490 : (List.range' 32490 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32490 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 5 7
    partners32490_11065
    (checked_append 11070 6 1 partners32490_11070 partners32490_11076)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32491 : (List.range' 32491 2).all checkCoverage=true := indexed_coverage_range 32491 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32490 : (List.range' 32490 3).all checkCoverage=true :=
  (checked_append 32490 1 2 cornerCoverage32490 cornerBlock32491)
set_option maxRecDepth 20000 in
private theorem partners32493_11065 : (List.range' 11065 5).all (neighborCheck 32493)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32493_11070 : (List.range' 11070 6).all (neighborCheck 32493)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32493_11076 : (List.range' 11076 1).all (neighborCheck 32493)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32493 : (List.range' 32493 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32493 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 5 7
    partners32493_11065
    (checked_append 11070 6 1 partners32493_11070 partners32493_11076)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32494 : (List.range' 32494 2).all checkCoverage=true := indexed_coverage_range 32494 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32493 : (List.range' 32493 3).all checkCoverage=true :=
  (checked_append 32493 1 2 cornerCoverage32493 cornerBlock32494)
set_option maxRecDepth 20000 in
private theorem partners32496_11065 : (List.range' 11065 5).all (neighborCheck 32496)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32496_11070 : (List.range' 11070 6).all (neighborCheck 32496)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32496_11076 : (List.range' 11076 1).all (neighborCheck 32496)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32496 : (List.range' 32496 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32496 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 5 7
    partners32496_11065
    (checked_append 11070 6 1 partners32496_11070 partners32496_11076)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32497 : (List.range' 32497 2).all checkCoverage=true := indexed_coverage_range 32497 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32499_11065 : (List.range' 11065 5).all (neighborCheck 32499)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32499_11070 : (List.range' 11070 6).all (neighborCheck 32499)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32499_11076 : (List.range' 11076 1).all (neighborCheck 32499)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32499 : (List.range' 32499 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32499 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 5 7
    partners32499_11065
    (checked_append 11070 6 1 partners32499_11070 partners32499_11076)))

theorem coverRun32496 : (List.range' 32496 4).all checkCoverage=true :=
  (checked_append 32496 1 3
    cornerCoverage32496
    (checked_append 32497 2 1 cornerBlock32497 cornerCoverage32499))
set_option maxRecDepth 20000 in
private theorem cornerBlock32500 : (List.range' 32500 2).all checkCoverage=true := indexed_coverage_range 32500 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32502_11065 : (List.range' 11065 5).all (neighborCheck 32502)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32502_11070 : (List.range' 11070 6).all (neighborCheck 32502)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32502_11076 : (List.range' 11076 1).all (neighborCheck 32502)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32502 : (List.range' 32502 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32502 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 5 7
    partners32502_11065
    (checked_append 11070 6 1 partners32502_11070 partners32502_11076)))

theorem coverRun32500 : (List.range' 32500 3).all checkCoverage=true :=
  (checked_append 32500 2 1 cornerBlock32500 cornerCoverage32502)
theorem coverageStar60_9 (a : Nat) (lo : 32460≤a) (hi : a<32503) : checkCoverage a=true := by
  by_cases s32481 : a<32481
  ·
    by_cases s32469 : a<32469
    ·
      by_cases s32462 : a<32462
      ·
        exact List.all_eq_true.mp coverRun32460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32465 : a<32465
        ·
          exact List.all_eq_true.mp coverRun32462 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32465 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32473 : a<32473
      ·
        by_cases s32471 : a<32471
        ·
          exact List.all_eq_true.mp coverRun32469 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32471 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32477 : a<32477
        ·
          exact List.all_eq_true.mp coverRun32473 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32477 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32490 : a<32490
    ·
      by_cases s32484 : a<32484
      ·
        exact List.all_eq_true.mp coverRun32481 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32487 : a<32487
        ·
          exact List.all_eq_true.mp coverRun32484 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32487 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32496 : a<32496
      ·
        by_cases s32493 : a<32493
        ·
          exact List.all_eq_true.mp coverRun32490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32493 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32500 : a<32500
        ·
          exact List.all_eq_true.mp coverRun32496 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
