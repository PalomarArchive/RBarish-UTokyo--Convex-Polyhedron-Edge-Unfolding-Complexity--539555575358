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
private theorem partners25341_12649 : (List.range' 12649 7).all (neighborCheck 25341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25341_12656 : (List.range' 12656 10).all (neighborCheck 25341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25341_12666 : (List.range' 12666 10).all (neighborCheck 25341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25341_12676 : (List.range' 12676 10).all (neighborCheck 25341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25341_12686 : (List.range' 12686 10).all (neighborCheck 25341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25341_12696 : (List.range' 12696 10).all (neighborCheck 25341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25341_12706 : (List.range' 12706 8).all (neighborCheck 25341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25341 : (List.range' 25341 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25341 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25341_12649
      (checked_append 12656 10 10 partners25341_12656 partners25341_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25341_12676 partners25341_12686)
      (checked_append 12696 10 8 partners25341_12696 partners25341_12706))))

theorem coverRun25341 : (List.range' 25341 1).all checkCoverage=true :=
  cornerCoverage25341
set_option maxRecDepth 20000 in
theorem coverRun25342 : (List.range' 25342 2).all checkCoverage=true := indexed_coverage_range 25342 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25344_12649 : (List.range' 12649 7).all (neighborCheck 25344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25344_12656 : (List.range' 12656 10).all (neighborCheck 25344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25344_12666 : (List.range' 12666 10).all (neighborCheck 25344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25344_12676 : (List.range' 12676 10).all (neighborCheck 25344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25344_12686 : (List.range' 12686 10).all (neighborCheck 25344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25344_12696 : (List.range' 12696 10).all (neighborCheck 25344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25344_12706 : (List.range' 12706 8).all (neighborCheck 25344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25344 : (List.range' 25344 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25344 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25344_12649
      (checked_append 12656 10 10 partners25344_12656 partners25344_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25344_12676 partners25344_12686)
      (checked_append 12696 10 8 partners25344_12696 partners25344_12706))))

theorem coverRun25344 : (List.range' 25344 1).all checkCoverage=true :=
  cornerCoverage25344
set_option maxRecDepth 20000 in
theorem coverRun25345 : (List.range' 25345 2).all checkCoverage=true := indexed_coverage_range 25345 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25347_12649 : (List.range' 12649 7).all (neighborCheck 25347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25347_12656 : (List.range' 12656 10).all (neighborCheck 25347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25347_12666 : (List.range' 12666 10).all (neighborCheck 25347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25347_12676 : (List.range' 12676 10).all (neighborCheck 25347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25347_12686 : (List.range' 12686 10).all (neighborCheck 25347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25347_12696 : (List.range' 12696 10).all (neighborCheck 25347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25347_12706 : (List.range' 12706 8).all (neighborCheck 25347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25347 : (List.range' 25347 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25347 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25347_12649
      (checked_append 12656 10 10 partners25347_12656 partners25347_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25347_12676 partners25347_12686)
      (checked_append 12696 10 8 partners25347_12696 partners25347_12706))))

theorem coverRun25347 : (List.range' 25347 1).all checkCoverage=true :=
  cornerCoverage25347
set_option maxRecDepth 20000 in
theorem coverRun25348 : (List.range' 25348 2).all checkCoverage=true := indexed_coverage_range 25348 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25350_12649 : (List.range' 12649 7).all (neighborCheck 25350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25350_12656 : (List.range' 12656 10).all (neighborCheck 25350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25350_12666 : (List.range' 12666 10).all (neighborCheck 25350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25350_12676 : (List.range' 12676 10).all (neighborCheck 25350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25350_12686 : (List.range' 12686 10).all (neighborCheck 25350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25350_12696 : (List.range' 12696 10).all (neighborCheck 25350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25350_12706 : (List.range' 12706 8).all (neighborCheck 25350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25350 : (List.range' 25350 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25350 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25350_12649
      (checked_append 12656 10 10 partners25350_12656 partners25350_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25350_12676 partners25350_12686)
      (checked_append 12696 10 8 partners25350_12696 partners25350_12706))))

theorem coverRun25350 : (List.range' 25350 1).all checkCoverage=true :=
  cornerCoverage25350
set_option maxRecDepth 20000 in
theorem coverRun25351 : (List.range' 25351 2).all checkCoverage=true := indexed_coverage_range 25351 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25353_12649 : (List.range' 12649 7).all (neighborCheck 25353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25353_12656 : (List.range' 12656 10).all (neighborCheck 25353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25353_12666 : (List.range' 12666 10).all (neighborCheck 25353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25353_12676 : (List.range' 12676 10).all (neighborCheck 25353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25353_12686 : (List.range' 12686 10).all (neighborCheck 25353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25353_12696 : (List.range' 12696 10).all (neighborCheck 25353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25353_12706 : (List.range' 12706 8).all (neighborCheck 25353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25353 : (List.range' 25353 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25353 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25353_12649
      (checked_append 12656 10 10 partners25353_12656 partners25353_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25353_12676 partners25353_12686)
      (checked_append 12696 10 8 partners25353_12696 partners25353_12706))))

theorem coverRun25353 : (List.range' 25353 1).all checkCoverage=true :=
  cornerCoverage25353
set_option maxRecDepth 20000 in
theorem coverRun25354 : (List.range' 25354 2).all checkCoverage=true := indexed_coverage_range 25354 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25356_12649 : (List.range' 12649 7).all (neighborCheck 25356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25356_12656 : (List.range' 12656 10).all (neighborCheck 25356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25356_12666 : (List.range' 12666 10).all (neighborCheck 25356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25356_12676 : (List.range' 12676 10).all (neighborCheck 25356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25356_12686 : (List.range' 12686 10).all (neighborCheck 25356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25356_12696 : (List.range' 12696 10).all (neighborCheck 25356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25356_12706 : (List.range' 12706 8).all (neighborCheck 25356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25356 : (List.range' 25356 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25356 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25356_12649
      (checked_append 12656 10 10 partners25356_12656 partners25356_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25356_12676 partners25356_12686)
      (checked_append 12696 10 8 partners25356_12696 partners25356_12706))))

theorem coverRun25356 : (List.range' 25356 1).all checkCoverage=true :=
  cornerCoverage25356
set_option maxRecDepth 20000 in
theorem coverRun25357 : (List.range' 25357 2).all checkCoverage=true := indexed_coverage_range 25357 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25359_12649 : (List.range' 12649 7).all (neighborCheck 25359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25359_12656 : (List.range' 12656 10).all (neighborCheck 25359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25359_12666 : (List.range' 12666 10).all (neighborCheck 25359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25359_12676 : (List.range' 12676 10).all (neighborCheck 25359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25359_12686 : (List.range' 12686 10).all (neighborCheck 25359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25359_12696 : (List.range' 12696 10).all (neighborCheck 25359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25359_12706 : (List.range' 12706 8).all (neighborCheck 25359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25359 : (List.range' 25359 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25359 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25359_12649
      (checked_append 12656 10 10 partners25359_12656 partners25359_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25359_12676 partners25359_12686)
      (checked_append 12696 10 8 partners25359_12696 partners25359_12706))))

theorem coverRun25359 : (List.range' 25359 1).all checkCoverage=true :=
  cornerCoverage25359
set_option maxRecDepth 20000 in
theorem coverRun25360 : (List.range' 25360 2).all checkCoverage=true := indexed_coverage_range 25360 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25362_12649 : (List.range' 12649 7).all (neighborCheck 25362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25362_12656 : (List.range' 12656 10).all (neighborCheck 25362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25362_12666 : (List.range' 12666 10).all (neighborCheck 25362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25362_12676 : (List.range' 12676 10).all (neighborCheck 25362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25362_12686 : (List.range' 12686 10).all (neighborCheck 25362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25362_12696 : (List.range' 12696 10).all (neighborCheck 25362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25362_12706 : (List.range' 12706 8).all (neighborCheck 25362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25362 : (List.range' 25362 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25362 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25362_12649
      (checked_append 12656 10 10 partners25362_12656 partners25362_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25362_12676 partners25362_12686)
      (checked_append 12696 10 8 partners25362_12696 partners25362_12706))))

theorem coverRun25362 : (List.range' 25362 1).all checkCoverage=true :=
  cornerCoverage25362
set_option maxRecDepth 20000 in
theorem coverRun25363 : (List.range' 25363 2).all checkCoverage=true := indexed_coverage_range 25363 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25365_12649 : (List.range' 12649 7).all (neighborCheck 25365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25365_12656 : (List.range' 12656 10).all (neighborCheck 25365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25365_12666 : (List.range' 12666 10).all (neighborCheck 25365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25365_12676 : (List.range' 12676 10).all (neighborCheck 25365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25365_12686 : (List.range' 12686 10).all (neighborCheck 25365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25365_12696 : (List.range' 12696 10).all (neighborCheck 25365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25365_12706 : (List.range' 12706 8).all (neighborCheck 25365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25365 : (List.range' 25365 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25365 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25365_12649
      (checked_append 12656 10 10 partners25365_12656 partners25365_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25365_12676 partners25365_12686)
      (checked_append 12696 10 8 partners25365_12696 partners25365_12706))))

theorem coverRun25365 : (List.range' 25365 1).all checkCoverage=true :=
  cornerCoverage25365
set_option maxRecDepth 20000 in
theorem coverRun25366 : (List.range' 25366 2).all checkCoverage=true := indexed_coverage_range 25366 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar46_3 (a : Nat) (lo : 25341≤a) (hi : a<25368) : checkCoverage a=true := by
  by_cases s25354 : a<25354
  ·
    by_cases s25347 : a<25347
    ·
      by_cases s25344 : a<25344
      ·
        by_cases s25342 : a<25342
        ·
          exact List.all_eq_true.mp coverRun25341 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25342 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25345 : a<25345
        ·
          exact List.all_eq_true.mp coverRun25344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25345 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25350 : a<25350
      ·
        by_cases s25348 : a<25348
        ·
          exact List.all_eq_true.mp coverRun25347 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25348 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25351 : a<25351
        ·
          exact List.all_eq_true.mp coverRun25350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25353 : a<25353
          ·
            exact List.all_eq_true.mp coverRun25351 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25353 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25360 : a<25360
    ·
      by_cases s25357 : a<25357
      ·
        by_cases s25356 : a<25356
        ·
          exact List.all_eq_true.mp coverRun25354 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25356 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25359 : a<25359
        ·
          exact List.all_eq_true.mp coverRun25357 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25359 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25363 : a<25363
      ·
        by_cases s25362 : a<25362
        ·
          exact List.all_eq_true.mp coverRun25360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25362 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25365 : a<25365
        ·
          exact List.all_eq_true.mp coverRun25363 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25366 : a<25366
          ·
            exact List.all_eq_true.mp coverRun25365 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25366 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
