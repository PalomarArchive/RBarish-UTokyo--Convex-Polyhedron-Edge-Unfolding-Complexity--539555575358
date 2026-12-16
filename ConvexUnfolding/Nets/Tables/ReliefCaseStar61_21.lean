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
private theorem cornerBlock33454 : (List.range' 33454 2).all checkCoverage=true := indexed_coverage_range 33454 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33456_10358 : (List.range' 10358 5).all (neighborCheck 33456)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33456_10363 : (List.range' 10363 5).all (neighborCheck 33456)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33456_10368 : (List.range' 10368 6).all (neighborCheck 33456)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33456_10374 : (List.range' 10374 5).all (neighborCheck 33456)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33456 : (List.range' 33456 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33456 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 10 11
    (checked_append 10358 5 5 partners33456_10358 partners33456_10363)
    (checked_append 10368 6 5 partners33456_10368 partners33456_10374)))

theorem coverRun33454 : (List.range' 33454 3).all checkCoverage=true :=
  (checked_append 33454 2 1 cornerBlock33454 cornerCoverage33456)
set_option maxRecDepth 20000 in
private theorem cornerBlock33457 : (List.range' 33457 2).all checkCoverage=true := indexed_coverage_range 33457 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33459_10358 : (List.range' 10358 5).all (neighborCheck 33459)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33459_10363 : (List.range' 10363 5).all (neighborCheck 33459)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33459_10368 : (List.range' 10368 6).all (neighborCheck 33459)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33459_10374 : (List.range' 10374 5).all (neighborCheck 33459)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33459 : (List.range' 33459 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33459 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 10 11
    (checked_append 10358 5 5 partners33459_10358 partners33459_10363)
    (checked_append 10368 6 5 partners33459_10368 partners33459_10374)))

theorem coverRun33457 : (List.range' 33457 3).all checkCoverage=true :=
  (checked_append 33457 2 1 cornerBlock33457 cornerCoverage33459)
set_option maxRecDepth 20000 in
private theorem cornerBlock33460 : (List.range' 33460 2).all checkCoverage=true := indexed_coverage_range 33460 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33462_10358 : (List.range' 10358 5).all (neighborCheck 33462)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33462_10363 : (List.range' 10363 5).all (neighborCheck 33462)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33462_10368 : (List.range' 10368 5).all (neighborCheck 33462)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33462_10373 : (List.range' 10373 6).all (neighborCheck 33462)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33462 : (List.range' 33462 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33462 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 10 11
    (checked_append 10358 5 5 partners33462_10358 partners33462_10363)
    (checked_append 10368 5 6 partners33462_10368 partners33462_10373)))

theorem coverRun33460 : (List.range' 33460 3).all checkCoverage=true :=
  (checked_append 33460 2 1 cornerBlock33460 cornerCoverage33462)
set_option maxRecDepth 20000 in
private theorem cornerBlock33463 : (List.range' 33463 2).all checkCoverage=true := indexed_coverage_range 33463 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33465_10358 : (List.range' 10358 5).all (neighborCheck 33465)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33465_10363 : (List.range' 10363 5).all (neighborCheck 33465)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33465_10368 : (List.range' 10368 5).all (neighborCheck 33465)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33465_10373 : (List.range' 10373 6).all (neighborCheck 33465)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33465 : (List.range' 33465 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33465 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 10 11
    (checked_append 10358 5 5 partners33465_10358 partners33465_10363)
    (checked_append 10368 5 6 partners33465_10368 partners33465_10373)))

theorem coverRun33463 : (List.range' 33463 3).all checkCoverage=true :=
  (checked_append 33463 2 1 cornerBlock33463 cornerCoverage33465)
set_option maxRecDepth 20000 in
theorem coverRun33466 : (List.range' 33466 2).all checkCoverage=true := indexed_coverage_range 33466 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33468_10358 : (List.range' 10358 5).all (neighborCheck 33468)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33468_10363 : (List.range' 10363 5).all (neighborCheck 33468)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33468_10368 : (List.range' 10368 5).all (neighborCheck 33468)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33468_10373 : (List.range' 10373 6).all (neighborCheck 33468)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33468 : (List.range' 33468 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33468 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 10 11
    (checked_append 10358 5 5 partners33468_10358 partners33468_10363)
    (checked_append 10368 5 6 partners33468_10368 partners33468_10373)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33469 : (List.range' 33469 2).all checkCoverage=true := indexed_coverage_range 33469 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33468 : (List.range' 33468 3).all checkCoverage=true :=
  (checked_append 33468 1 2 cornerCoverage33468 cornerBlock33469)
set_option maxRecDepth 20000 in
private theorem partners33471_10358 : (List.range' 10358 5).all (neighborCheck 33471)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33471_10363 : (List.range' 10363 5).all (neighborCheck 33471)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33471_10368 : (List.range' 10368 5).all (neighborCheck 33471)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33471_10373 : (List.range' 10373 6).all (neighborCheck 33471)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33471 : (List.range' 33471 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33471 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 10 11
    (checked_append 10358 5 5 partners33471_10358 partners33471_10363)
    (checked_append 10368 5 6 partners33471_10368 partners33471_10373)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33472 : (List.range' 33472 2).all checkCoverage=true := indexed_coverage_range 33472 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33471 : (List.range' 33471 3).all checkCoverage=true :=
  (checked_append 33471 1 2 cornerCoverage33471 cornerBlock33472)
set_option maxRecDepth 20000 in
private theorem partners33474_10358 : (List.range' 10358 5).all (neighborCheck 33474)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33474_10363 : (List.range' 10363 5).all (neighborCheck 33474)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33474_10368 : (List.range' 10368 5).all (neighborCheck 33474)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33474_10373 : (List.range' 10373 6).all (neighborCheck 33474)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33474 : (List.range' 33474 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33474 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 10 11
    (checked_append 10358 5 5 partners33474_10358 partners33474_10363)
    (checked_append 10368 5 6 partners33474_10368 partners33474_10373)))

theorem coverRun33474 : (List.range' 33474 1).all checkCoverage=true :=
  cornerCoverage33474
set_option maxRecDepth 20000 in
private theorem partners33475_11619 : (List.range' 11619 6).all (neighborCheck 33475)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33475_11625 : (List.range' 11625 5).all (neighborCheck 33475)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33475_11630 : (List.range' 11630 5).all (neighborCheck 33475)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33475_11635 : (List.range' 11635 2).all (neighborCheck 33475)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33475 : (List.range' 33475 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33475 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 6 5 partners33475_11619 partners33475_11625)
    (checked_append 11630 5 2 partners33475_11630 partners33475_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33476 : (List.range' 33476 2).all checkCoverage=true := indexed_coverage_range 33476 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33475 : (List.range' 33475 3).all checkCoverage=true :=
  (checked_append 33475 1 2 cornerCoverage33475 cornerBlock33476)
set_option maxRecDepth 20000 in
theorem coverRun33478 : (List.range' 33478 2).all checkCoverage=true := indexed_coverage_range 33478 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar61_21 (a : Nat) (lo : 33454≤a) (hi : a<33480) : checkCoverage a=true := by
  by_cases s33468 : a<33468
  ·
    by_cases s33460 : a<33460
    ·
      by_cases s33457 : a<33457
      ·
        exact List.all_eq_true.mp coverRun33454 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33457 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33463 : a<33463
      ·
        exact List.all_eq_true.mp coverRun33460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33466 : a<33466
        ·
          exact List.all_eq_true.mp coverRun33463 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33466 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33474 : a<33474
    ·
      by_cases s33471 : a<33471
      ·
        exact List.all_eq_true.mp coverRun33468 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33471 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33475 : a<33475
      ·
        exact List.all_eq_true.mp coverRun33474 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33478 : a<33478
        ·
          exact List.all_eq_true.mp coverRun33475 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33478 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
