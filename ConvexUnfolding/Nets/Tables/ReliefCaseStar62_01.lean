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
private theorem partners33531_11619 : (List.range' 11619 5).all (neighborCheck 33531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33531_11624 : (List.range' 11624 6).all (neighborCheck 33531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33531_11630 : (List.range' 11630 5).all (neighborCheck 33531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33531_11635 : (List.range' 11635 2).all (neighborCheck 33531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33531 : (List.range' 33531 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33531 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 5 6 partners33531_11619 partners33531_11624)
    (checked_append 11630 5 2 partners33531_11630 partners33531_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33532 : (List.range' 33532 2).all checkCoverage=true := indexed_coverage_range 33532 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33531 : (List.range' 33531 3).all checkCoverage=true :=
  (checked_append 33531 1 2 cornerCoverage33531 cornerBlock33532)
set_option maxRecDepth 20000 in
private theorem partners33534_11619 : (List.range' 11619 5).all (neighborCheck 33534)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33534_11624 : (List.range' 11624 6).all (neighborCheck 33534)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33534_11630 : (List.range' 11630 5).all (neighborCheck 33534)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33534_11635 : (List.range' 11635 2).all (neighborCheck 33534)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33534 : (List.range' 33534 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33534 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 5 6 partners33534_11619 partners33534_11624)
    (checked_append 11630 5 2 partners33534_11630 partners33534_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33535 : (List.range' 33535 2).all checkCoverage=true := indexed_coverage_range 33535 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33534 : (List.range' 33534 3).all checkCoverage=true :=
  (checked_append 33534 1 2 cornerCoverage33534 cornerBlock33535)
set_option maxRecDepth 20000 in
private theorem partners33537_11619 : (List.range' 11619 5).all (neighborCheck 33537)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33537_11624 : (List.range' 11624 5).all (neighborCheck 33537)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33537_11629 : (List.range' 11629 6).all (neighborCheck 33537)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33537_11635 : (List.range' 11635 2).all (neighborCheck 33537)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33537 : (List.range' 33537 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33537 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 10 8
    (checked_append 11619 5 5 partners33537_11619 partners33537_11624)
    (checked_append 11629 6 2 partners33537_11629 partners33537_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33538 : (List.range' 33538 2).all checkCoverage=true := indexed_coverage_range 33538 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33537 : (List.range' 33537 3).all checkCoverage=true :=
  (checked_append 33537 1 2 cornerCoverage33537 cornerBlock33538)
set_option maxRecDepth 20000 in
private theorem partners33540_11619 : (List.range' 11619 5).all (neighborCheck 33540)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33540_11624 : (List.range' 11624 5).all (neighborCheck 33540)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33540_11629 : (List.range' 11629 6).all (neighborCheck 33540)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33540_11635 : (List.range' 11635 2).all (neighborCheck 33540)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33540 : (List.range' 33540 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33540 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 10 8
    (checked_append 11619 5 5 partners33540_11619 partners33540_11624)
    (checked_append 11629 6 2 partners33540_11629 partners33540_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33541 : (List.range' 33541 2).all checkCoverage=true := indexed_coverage_range 33541 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33540 : (List.range' 33540 3).all checkCoverage=true :=
  (checked_append 33540 1 2 cornerCoverage33540 cornerBlock33541)
set_option maxRecDepth 20000 in
private theorem partners33543_11619 : (List.range' 11619 5).all (neighborCheck 33543)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33543_11624 : (List.range' 11624 5).all (neighborCheck 33543)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33543_11629 : (List.range' 11629 6).all (neighborCheck 33543)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33543_11635 : (List.range' 11635 2).all (neighborCheck 33543)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33543 : (List.range' 33543 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33543 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 10 8
    (checked_append 11619 5 5 partners33543_11619 partners33543_11624)
    (checked_append 11629 6 2 partners33543_11629 partners33543_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33544 : (List.range' 33544 1).all checkCoverage=true := indexed_coverage_range 33544 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33543 : (List.range' 33543 2).all checkCoverage=true :=
  (checked_append 33543 1 1 cornerCoverage33543 cornerBlock33544)
set_option maxRecDepth 20000 in
private theorem cornerBlock33545 : (List.range' 33545 1).all checkCoverage=true := indexed_coverage_range 33545 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33546_11619 : (List.range' 11619 5).all (neighborCheck 33546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33546_11624 : (List.range' 11624 5).all (neighborCheck 33546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33546_11629 : (List.range' 11629 6).all (neighborCheck 33546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33546_11635 : (List.range' 11635 2).all (neighborCheck 33546)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33546 : (List.range' 33546 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33546 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 10 8
    (checked_append 11619 5 5 partners33546_11619 partners33546_11624)
    (checked_append 11629 6 2 partners33546_11629 partners33546_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33547 : (List.range' 33547 2).all checkCoverage=true := indexed_coverage_range 33547 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33545 : (List.range' 33545 4).all checkCoverage=true :=
  (checked_append 33545 1 3
    cornerBlock33545
    (checked_append 33546 1 2 cornerCoverage33546 cornerBlock33547))
set_option maxRecDepth 20000 in
private theorem partners33549_11619 : (List.range' 11619 5).all (neighborCheck 33549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33549_11624 : (List.range' 11624 5).all (neighborCheck 33549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33549_11629 : (List.range' 11629 6).all (neighborCheck 33549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33549_11635 : (List.range' 11635 2).all (neighborCheck 33549)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33549 : (List.range' 33549 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33549 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 10 8
    (checked_append 11619 5 5 partners33549_11619 partners33549_11624)
    (checked_append 11629 6 2 partners33549_11629 partners33549_11635)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33550 : (List.range' 33550 2).all checkCoverage=true := indexed_coverage_range 33550 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33549 : (List.range' 33549 3).all checkCoverage=true :=
  (checked_append 33549 1 2 cornerCoverage33549 cornerBlock33550)
set_option maxRecDepth 20000 in
private theorem partners33552_11619 : (List.range' 11619 5).all (neighborCheck 33552)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33552_11624 : (List.range' 11624 5).all (neighborCheck 33552)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33552_11629 : (List.range' 11629 5).all (neighborCheck 33552)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33552_11634 : (List.range' 11634 3).all (neighborCheck 33552)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33552 : (List.range' 33552 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33552 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 10 8
    (checked_append 11619 5 5 partners33552_11619 partners33552_11624)
    (checked_append 11629 5 3 partners33552_11629 partners33552_11634)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33553 : (List.range' 33553 2).all checkCoverage=true := indexed_coverage_range 33553 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33552 : (List.range' 33552 3).all checkCoverage=true :=
  (checked_append 33552 1 2 cornerCoverage33552 cornerBlock33553)
set_option maxRecDepth 20000 in
private theorem partners33555_11619 : (List.range' 11619 5).all (neighborCheck 33555)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33555_11624 : (List.range' 11624 5).all (neighborCheck 33555)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33555_11629 : (List.range' 11629 5).all (neighborCheck 33555)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33555_11634 : (List.range' 11634 3).all (neighborCheck 33555)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33555 : (List.range' 33555 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33555 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 10 8
    (checked_append 11619 5 5 partners33555_11619 partners33555_11624)
    (checked_append 11629 5 3 partners33555_11629 partners33555_11634)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33556 : (List.range' 33556 2).all checkCoverage=true := indexed_coverage_range 33556 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33555 : (List.range' 33555 3).all checkCoverage=true :=
  (checked_append 33555 1 2 cornerCoverage33555 cornerBlock33556)
set_option maxRecDepth 20000 in
theorem coverRun33558 : (List.range' 33558 5).all checkCoverage=true := indexed_coverage_range 33558 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33563 : (List.range' 33563 4).all checkCoverage=true := indexed_coverage_range 33563 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33567 : (List.range' 33567 6).all checkCoverage=true := indexed_coverage_range 33567 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33573 : (List.range' 33573 9).all checkCoverage=true := indexed_coverage_range 33573 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33582 : (List.range' 33582 1).all checkCoverage=true := indexed_coverage_range 33582 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_1 (a : Nat) (lo : 33531≤a) (hi : a<33583) : checkCoverage a=true := by
  by_cases s33552 : a<33552
  ·
    by_cases s33540 : a<33540
    ·
      by_cases s33534 : a<33534
      ·
        exact List.all_eq_true.mp coverRun33531 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33537 : a<33537
        ·
          exact List.all_eq_true.mp coverRun33534 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33537 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33545 : a<33545
      ·
        by_cases s33543 : a<33543
        ·
          exact List.all_eq_true.mp coverRun33540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33543 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33549 : a<33549
        ·
          exact List.all_eq_true.mp coverRun33545 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33549 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33563 : a<33563
    ·
      by_cases s33555 : a<33555
      ·
        exact List.all_eq_true.mp coverRun33552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33558 : a<33558
        ·
          exact List.all_eq_true.mp coverRun33555 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33558 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33573 : a<33573
      ·
        by_cases s33567 : a<33567
        ·
          exact List.all_eq_true.mp coverRun33563 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33567 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33582 : a<33582
        ·
          exact List.all_eq_true.mp coverRun33573 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33582 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
