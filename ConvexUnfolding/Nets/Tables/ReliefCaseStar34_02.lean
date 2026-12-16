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
private theorem partners18720_17365 : (List.range' 17365 5).all (neighborCheck 18720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18720_17370 : (List.range' 17370 10).all (neighborCheck 18720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18720_17380 : (List.range' 17380 10).all (neighborCheck 18720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18720_17390 : (List.range' 17390 10).all (neighborCheck 18720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18720_17400 : (List.range' 17400 10).all (neighborCheck 18720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18720_17410 : (List.range' 17410 10).all (neighborCheck 18720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18720_17420 : (List.range' 17420 10).all (neighborCheck 18720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18720_17430 : (List.range' 17430 10).all (neighborCheck 18720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18720_17440 : (List.range' 17440 10).all (neighborCheck 18720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18720_17450 : (List.range' 17450 10).all (neighborCheck 18720)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18720 : (List.range' 18720 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18720 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18720_17365 partners18720_17370)
      (checked_append 17380 10 20
        partners18720_17380
        (checked_append 17390 10 10 partners18720_17390 partners18720_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18720_17410 partners18720_17420)
      (checked_append 17430 10 20
        partners18720_17430
        (checked_append 17440 10 10 partners18720_17440 partners18720_17450)))))

theorem coverRun18720 : (List.range' 18720 1).all checkCoverage=true :=
  cornerCoverage18720
set_option maxRecDepth 20000 in
theorem coverRun18721 : (List.range' 18721 2).all checkCoverage=true := indexed_coverage_range 18721 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18723_17365 : (List.range' 17365 5).all (neighborCheck 18723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18723_17370 : (List.range' 17370 10).all (neighborCheck 18723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18723_17380 : (List.range' 17380 10).all (neighborCheck 18723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18723_17390 : (List.range' 17390 10).all (neighborCheck 18723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18723_17400 : (List.range' 17400 10).all (neighborCheck 18723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18723_17410 : (List.range' 17410 10).all (neighborCheck 18723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18723_17420 : (List.range' 17420 10).all (neighborCheck 18723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18723_17430 : (List.range' 17430 10).all (neighborCheck 18723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18723_17440 : (List.range' 17440 10).all (neighborCheck 18723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18723_17450 : (List.range' 17450 10).all (neighborCheck 18723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18723 : (List.range' 18723 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18723 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18723_17365 partners18723_17370)
      (checked_append 17380 10 20
        partners18723_17380
        (checked_append 17390 10 10 partners18723_17390 partners18723_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18723_17410 partners18723_17420)
      (checked_append 17430 10 20
        partners18723_17430
        (checked_append 17440 10 10 partners18723_17440 partners18723_17450)))))

theorem coverRun18723 : (List.range' 18723 1).all checkCoverage=true :=
  cornerCoverage18723
set_option maxRecDepth 20000 in
theorem coverRun18724 : (List.range' 18724 2).all checkCoverage=true := indexed_coverage_range 18724 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18726_17365 : (List.range' 17365 5).all (neighborCheck 18726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18726_17370 : (List.range' 17370 10).all (neighborCheck 18726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18726_17380 : (List.range' 17380 10).all (neighborCheck 18726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18726_17390 : (List.range' 17390 10).all (neighborCheck 18726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18726_17400 : (List.range' 17400 10).all (neighborCheck 18726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18726_17410 : (List.range' 17410 10).all (neighborCheck 18726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18726_17420 : (List.range' 17420 10).all (neighborCheck 18726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18726_17430 : (List.range' 17430 10).all (neighborCheck 18726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18726_17440 : (List.range' 17440 10).all (neighborCheck 18726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18726_17450 : (List.range' 17450 10).all (neighborCheck 18726)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18726 : (List.range' 18726 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18726 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18726_17365 partners18726_17370)
      (checked_append 17380 10 20
        partners18726_17380
        (checked_append 17390 10 10 partners18726_17390 partners18726_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18726_17410 partners18726_17420)
      (checked_append 17430 10 20
        partners18726_17430
        (checked_append 17440 10 10 partners18726_17440 partners18726_17450)))))

theorem coverRun18726 : (List.range' 18726 1).all checkCoverage=true :=
  cornerCoverage18726
set_option maxRecDepth 20000 in
theorem coverRun18727 : (List.range' 18727 2).all checkCoverage=true := indexed_coverage_range 18727 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18729_17365 : (List.range' 17365 5).all (neighborCheck 18729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18729_17370 : (List.range' 17370 10).all (neighborCheck 18729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18729_17380 : (List.range' 17380 10).all (neighborCheck 18729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18729_17390 : (List.range' 17390 10).all (neighborCheck 18729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18729_17400 : (List.range' 17400 10).all (neighborCheck 18729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18729_17410 : (List.range' 17410 10).all (neighborCheck 18729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18729_17420 : (List.range' 17420 10).all (neighborCheck 18729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18729_17430 : (List.range' 17430 10).all (neighborCheck 18729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18729_17440 : (List.range' 17440 10).all (neighborCheck 18729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18729_17450 : (List.range' 17450 10).all (neighborCheck 18729)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18729 : (List.range' 18729 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18729 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18729_17365 partners18729_17370)
      (checked_append 17380 10 20
        partners18729_17380
        (checked_append 17390 10 10 partners18729_17390 partners18729_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18729_17410 partners18729_17420)
      (checked_append 17430 10 20
        partners18729_17430
        (checked_append 17440 10 10 partners18729_17440 partners18729_17450)))))

theorem coverRun18729 : (List.range' 18729 1).all checkCoverage=true :=
  cornerCoverage18729
set_option maxRecDepth 20000 in
theorem coverRun18730 : (List.range' 18730 2).all checkCoverage=true := indexed_coverage_range 18730 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18732_17365 : (List.range' 17365 5).all (neighborCheck 18732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18732_17370 : (List.range' 17370 10).all (neighborCheck 18732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18732_17380 : (List.range' 17380 10).all (neighborCheck 18732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18732_17390 : (List.range' 17390 10).all (neighborCheck 18732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18732_17400 : (List.range' 17400 10).all (neighborCheck 18732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18732_17410 : (List.range' 17410 10).all (neighborCheck 18732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18732_17420 : (List.range' 17420 10).all (neighborCheck 18732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18732_17430 : (List.range' 17430 10).all (neighborCheck 18732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18732_17440 : (List.range' 17440 10).all (neighborCheck 18732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18732_17450 : (List.range' 17450 10).all (neighborCheck 18732)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18732 : (List.range' 18732 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18732 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18732_17365 partners18732_17370)
      (checked_append 17380 10 20
        partners18732_17380
        (checked_append 17390 10 10 partners18732_17390 partners18732_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18732_17410 partners18732_17420)
      (checked_append 17430 10 20
        partners18732_17430
        (checked_append 17440 10 10 partners18732_17440 partners18732_17450)))))

theorem coverRun18732 : (List.range' 18732 1).all checkCoverage=true :=
  cornerCoverage18732
set_option maxRecDepth 20000 in
theorem coverRun18733 : (List.range' 18733 2).all checkCoverage=true := indexed_coverage_range 18733 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners18735_17365 : (List.range' 17365 5).all (neighborCheck 18735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18735_17370 : (List.range' 17370 10).all (neighborCheck 18735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18735_17380 : (List.range' 17380 10).all (neighborCheck 18735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18735_17390 : (List.range' 17390 10).all (neighborCheck 18735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18735_17400 : (List.range' 17400 10).all (neighborCheck 18735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18735_17410 : (List.range' 17410 10).all (neighborCheck 18735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18735_17420 : (List.range' 17420 10).all (neighborCheck 18735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18735_17430 : (List.range' 17430 10).all (neighborCheck 18735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18735_17440 : (List.range' 17440 10).all (neighborCheck 18735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners18735_17450 : (List.range' 17450 10).all (neighborCheck 18735)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage18735 : (List.range' 18735 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 18735 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners18735_17365 partners18735_17370)
      (checked_append 17380 10 20
        partners18735_17380
        (checked_append 17390 10 10 partners18735_17390 partners18735_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners18735_17410 partners18735_17420)
      (checked_append 17430 10 20
        partners18735_17430
        (checked_append 17440 10 10 partners18735_17440 partners18735_17450)))))

theorem coverRun18735 : (List.range' 18735 1).all checkCoverage=true :=
  cornerCoverage18735
set_option maxRecDepth 20000 in
theorem coverRun18736 : (List.range' 18736 2).all checkCoverage=true := indexed_coverage_range 18736 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar34_2 (a : Nat) (lo : 18720≤a) (hi : a<18738) : checkCoverage a=true := by
  by_cases s18729 : a<18729
  ·
    by_cases s18724 : a<18724
    ·
      by_cases s18721 : a<18721
      ·
        exact List.all_eq_true.mp coverRun18720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18723 : a<18723
        ·
          exact List.all_eq_true.mp coverRun18721 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18723 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18726 : a<18726
      ·
        exact List.all_eq_true.mp coverRun18724 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18727 : a<18727
        ·
          exact List.all_eq_true.mp coverRun18726 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18727 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s18733 : a<18733
    ·
      by_cases s18730 : a<18730
      ·
        exact List.all_eq_true.mp coverRun18729 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18732 : a<18732
        ·
          exact List.all_eq_true.mp coverRun18730 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18732 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18735 : a<18735
      ·
        exact List.all_eq_true.mp coverRun18733 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18736 : a<18736
        ·
          exact List.all_eq_true.mp coverRun18735 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18736 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
