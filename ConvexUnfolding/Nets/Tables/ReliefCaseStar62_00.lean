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
private theorem cornerBlock33480 : (List.range' 33480 3).all checkCoverage=true := indexed_coverage_range 33480 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33483_11242 : (List.range' 11242 5).all (neighborCheck 33483)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33483_11247 : (List.range' 11247 6).all (neighborCheck 33483)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33483_11253 : (List.range' 11253 2).all (neighborCheck 33483)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33483 : (List.range' 33483 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33483 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 5 8
    partners33483_11242
    (checked_append 11247 6 2 partners33483_11247 partners33483_11253)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33484 : (List.range' 33484 1).all checkCoverage=true := indexed_coverage_range 33484 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33480 : (List.range' 33480 5).all checkCoverage=true :=
  (checked_append 33480 3 2
    cornerBlock33480
    (checked_append 33483 1 1 cornerCoverage33483 cornerBlock33484))
set_option maxRecDepth 20000 in
private theorem cornerBlock33485 : (List.range' 33485 1).all checkCoverage=true := indexed_coverage_range 33485 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33486_11242 : (List.range' 11242 5).all (neighborCheck 33486)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33486_11247 : (List.range' 11247 6).all (neighborCheck 33486)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33486_11253 : (List.range' 11253 2).all (neighborCheck 33486)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33486 : (List.range' 33486 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33486 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 5 8
    partners33486_11242
    (checked_append 11247 6 2 partners33486_11247 partners33486_11253)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33487 : (List.range' 33487 2).all checkCoverage=true := indexed_coverage_range 33487 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33485 : (List.range' 33485 4).all checkCoverage=true :=
  (checked_append 33485 1 3
    cornerBlock33485
    (checked_append 33486 1 2 cornerCoverage33486 cornerBlock33487))
set_option maxRecDepth 20000 in
private theorem partners33489_11242 : (List.range' 11242 5).all (neighborCheck 33489)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33489_11247 : (List.range' 11247 6).all (neighborCheck 33489)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33489_11253 : (List.range' 11253 2).all (neighborCheck 33489)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33489 : (List.range' 33489 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33489 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 5 8
    partners33489_11242
    (checked_append 11247 6 2 partners33489_11247 partners33489_11253)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33490 : (List.range' 33490 2).all checkCoverage=true := indexed_coverage_range 33490 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33489 : (List.range' 33489 3).all checkCoverage=true :=
  (checked_append 33489 1 2 cornerCoverage33489 cornerBlock33490)
set_option maxRecDepth 20000 in
private theorem partners33492_11242 : (List.range' 11242 5).all (neighborCheck 33492)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33492_11247 : (List.range' 11247 6).all (neighborCheck 33492)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33492_11253 : (List.range' 11253 2).all (neighborCheck 33492)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33492 : (List.range' 33492 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33492 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 5 8
    partners33492_11242
    (checked_append 11247 6 2 partners33492_11247 partners33492_11253)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33493 : (List.range' 33493 2).all checkCoverage=true := indexed_coverage_range 33493 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33492 : (List.range' 33492 3).all checkCoverage=true :=
  (checked_append 33492 1 2 cornerCoverage33492 cornerBlock33493)
set_option maxRecDepth 20000 in
private theorem partners33495_11242 : (List.range' 11242 5).all (neighborCheck 33495)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33495_11247 : (List.range' 11247 6).all (neighborCheck 33495)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33495_11253 : (List.range' 11253 2).all (neighborCheck 33495)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33495 : (List.range' 33495 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33495 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 5 8
    partners33495_11242
    (checked_append 11247 6 2 partners33495_11247 partners33495_11253)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33496 : (List.range' 33496 2).all checkCoverage=true := indexed_coverage_range 33496 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33495 : (List.range' 33495 3).all checkCoverage=true :=
  (checked_append 33495 1 2 cornerCoverage33495 cornerBlock33496)
set_option maxRecDepth 20000 in
private theorem partners33498_11242 : (List.range' 11242 5).all (neighborCheck 33498)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33498_11247 : (List.range' 11247 5).all (neighborCheck 33498)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33498_11252 : (List.range' 11252 3).all (neighborCheck 33498)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33498 : (List.range' 33498 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33498 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 5 8
    partners33498_11242
    (checked_append 11247 5 3 partners33498_11247 partners33498_11252)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33499 : (List.range' 33499 2).all checkCoverage=true := indexed_coverage_range 33499 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33498 : (List.range' 33498 3).all checkCoverage=true :=
  (checked_append 33498 1 2 cornerCoverage33498 cornerBlock33499)
set_option maxRecDepth 20000 in
private theorem partners33501_11242 : (List.range' 11242 5).all (neighborCheck 33501)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33501_11247 : (List.range' 11247 5).all (neighborCheck 33501)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33501_11252 : (List.range' 11252 3).all (neighborCheck 33501)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33501 : (List.range' 33501 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33501 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 5 8
    partners33501_11242
    (checked_append 11247 5 3 partners33501_11247 partners33501_11252)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33502 : (List.range' 33502 4).all checkCoverage=true := indexed_coverage_range 33502 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33501 : (List.range' 33501 5).all checkCoverage=true :=
  (checked_append 33501 1 4 cornerCoverage33501 cornerBlock33502)
set_option maxRecDepth 20000 in
theorem coverRun33506 : (List.range' 33506 6).all checkCoverage=true := indexed_coverage_range 33506 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33512 : (List.range' 33512 4).all checkCoverage=true := indexed_coverage_range 33512 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33516_11619 : (List.range' 11619 6).all (neighborCheck 33516)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33516_11625 : (List.range' 11625 5).all (neighborCheck 33516)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33516_11630 : (List.range' 11630 5).all (neighborCheck 33516)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33516_11635 : (List.range' 11635 2).all (neighborCheck 33516)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33516 : (List.range' 33516 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33516 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 6 5 partners33516_11619 partners33516_11625)
    (checked_append 11630 5 2 partners33516_11630 partners33516_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33517 : (List.range' 33517 1).all checkCoverage=true := indexed_coverage_range 33517 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33516 : (List.range' 33516 2).all checkCoverage=true :=
  (checked_append 33516 1 1 cornerCoverage33516 cornerBlock33517)
set_option maxRecDepth 20000 in
private theorem cornerBlock33518 : (List.range' 33518 1).all checkCoverage=true := indexed_coverage_range 33518 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33519_11619 : (List.range' 11619 6).all (neighborCheck 33519)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33519_11625 : (List.range' 11625 5).all (neighborCheck 33519)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33519_11630 : (List.range' 11630 5).all (neighborCheck 33519)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33519_11635 : (List.range' 11635 2).all (neighborCheck 33519)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33519 : (List.range' 33519 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33519 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 6 5 partners33519_11619 partners33519_11625)
    (checked_append 11630 5 2 partners33519_11630 partners33519_11635)))

theorem coverRun33518 : (List.range' 33518 2).all checkCoverage=true :=
  (checked_append 33518 1 1 cornerBlock33518 cornerCoverage33519)
set_option maxRecDepth 20000 in
private theorem cornerBlock33520 : (List.range' 33520 2).all checkCoverage=true := indexed_coverage_range 33520 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33522_11619 : (List.range' 11619 5).all (neighborCheck 33522)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33522_11624 : (List.range' 11624 6).all (neighborCheck 33522)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33522_11630 : (List.range' 11630 5).all (neighborCheck 33522)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33522_11635 : (List.range' 11635 2).all (neighborCheck 33522)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33522 : (List.range' 33522 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33522 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 5 6 partners33522_11619 partners33522_11624)
    (checked_append 11630 5 2 partners33522_11630 partners33522_11635)))

theorem coverRun33520 : (List.range' 33520 3).all checkCoverage=true :=
  (checked_append 33520 2 1 cornerBlock33520 cornerCoverage33522)
set_option maxRecDepth 20000 in
private theorem cornerBlock33523 : (List.range' 33523 2).all checkCoverage=true := indexed_coverage_range 33523 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33525_11619 : (List.range' 11619 5).all (neighborCheck 33525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33525_11624 : (List.range' 11624 6).all (neighborCheck 33525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33525_11630 : (List.range' 11630 5).all (neighborCheck 33525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33525_11635 : (List.range' 11635 2).all (neighborCheck 33525)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33525 : (List.range' 33525 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33525 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 5 6 partners33525_11619 partners33525_11624)
    (checked_append 11630 5 2 partners33525_11630 partners33525_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33526 : (List.range' 33526 1).all checkCoverage=true := indexed_coverage_range 33526 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33523 : (List.range' 33523 4).all checkCoverage=true :=
  (checked_append 33523 2 2
    cornerBlock33523
    (checked_append 33525 1 1 cornerCoverage33525 cornerBlock33526))
set_option maxRecDepth 20000 in
private theorem cornerBlock33527 : (List.range' 33527 1).all checkCoverage=true := indexed_coverage_range 33527 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33528_11619 : (List.range' 11619 5).all (neighborCheck 33528)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33528_11624 : (List.range' 11624 6).all (neighborCheck 33528)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33528_11630 : (List.range' 11630 5).all (neighborCheck 33528)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33528_11635 : (List.range' 11635 2).all (neighborCheck 33528)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33528 : (List.range' 33528 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33528 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 5 6 partners33528_11619 partners33528_11624)
    (checked_append 11630 5 2 partners33528_11630 partners33528_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33529 : (List.range' 33529 2).all checkCoverage=true := indexed_coverage_range 33529 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33527 : (List.range' 33527 4).all checkCoverage=true :=
  (checked_append 33527 1 3
    cornerBlock33527
    (checked_append 33528 1 2 cornerCoverage33528 cornerBlock33529))
theorem coverageStar62_0 (a : Nat) (lo : 33480≤a) (hi : a<33531) : checkCoverage a=true := by
  by_cases s33506 : a<33506
  ·
    by_cases s33492 : a<33492
    ·
      by_cases s33485 : a<33485
      ·
        exact List.all_eq_true.mp coverRun33480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33489 : a<33489
        ·
          exact List.all_eq_true.mp coverRun33485 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33489 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33498 : a<33498
      ·
        by_cases s33495 : a<33495
        ·
          exact List.all_eq_true.mp coverRun33492 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33495 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33501 : a<33501
        ·
          exact List.all_eq_true.mp coverRun33498 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33501 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33518 : a<33518
    ·
      by_cases s33512 : a<33512
      ·
        exact List.all_eq_true.mp coverRun33506 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33516 : a<33516
        ·
          exact List.all_eq_true.mp coverRun33512 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33516 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33523 : a<33523
      ·
        by_cases s33520 : a<33520
        ·
          exact List.all_eq_true.mp coverRun33518 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33527 : a<33527
        ·
          exact List.all_eq_true.mp coverRun33523 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33527 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
