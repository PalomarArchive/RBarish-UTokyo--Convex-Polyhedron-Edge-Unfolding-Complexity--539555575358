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
theorem coverRun19440 : (List.range' 19440 16).all checkCoverage=true := indexed_coverage_range 19440 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19456 : (List.range' 19456 16).all checkCoverage=true := indexed_coverage_range 19456 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19472 : (List.range' 19472 16).all checkCoverage=true := indexed_coverage_range 19472 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19488 : (List.range' 19488 16).all checkCoverage=true := indexed_coverage_range 19488 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19504 : (List.range' 19504 7).all checkCoverage=true := indexed_coverage_range 19504 7 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19511_17365 : (List.range' 17365 5).all (neighborCheck 19511)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19511_17370 : (List.range' 17370 10).all (neighborCheck 19511)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19511_17380 : (List.range' 17380 10).all (neighborCheck 19511)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19511_17390 : (List.range' 17390 10).all (neighborCheck 19511)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19511_17400 : (List.range' 17400 10).all (neighborCheck 19511)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19511_17410 : (List.range' 17410 10).all (neighborCheck 19511)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19511_17420 : (List.range' 17420 10).all (neighborCheck 19511)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19511_17430 : (List.range' 17430 10).all (neighborCheck 19511)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19511_17440 : (List.range' 17440 10).all (neighborCheck 19511)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19511_17450 : (List.range' 17450 10).all (neighborCheck 19511)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19511 : (List.range' 19511 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19511 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19511_17365 partners19511_17370)
      (checked_append 17380 10 20
        partners19511_17380
        (checked_append 17390 10 10 partners19511_17390 partners19511_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19511_17410 partners19511_17420)
      (checked_append 17430 10 20
        partners19511_17430
        (checked_append 17440 10 10 partners19511_17440 partners19511_17450)))))

theorem coverRun19511 : (List.range' 19511 1).all checkCoverage=true :=
  cornerCoverage19511
set_option maxRecDepth 20000 in
theorem coverRun19512 : (List.range' 19512 16).all checkCoverage=true := indexed_coverage_range 19512 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19528 : (List.range' 19528 3).all checkCoverage=true := indexed_coverage_range 19528 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19531_17365 : (List.range' 17365 5).all (neighborCheck 19531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19531_17370 : (List.range' 17370 10).all (neighborCheck 19531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19531_17380 : (List.range' 17380 10).all (neighborCheck 19531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19531_17390 : (List.range' 17390 10).all (neighborCheck 19531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19531_17400 : (List.range' 17400 10).all (neighborCheck 19531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19531_17410 : (List.range' 17410 10).all (neighborCheck 19531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19531_17420 : (List.range' 17420 10).all (neighborCheck 19531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19531_17430 : (List.range' 17430 10).all (neighborCheck 19531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19531_17440 : (List.range' 17440 10).all (neighborCheck 19531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19531_17450 : (List.range' 17450 10).all (neighborCheck 19531)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19531 : (List.range' 19531 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19531 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19531_17365 partners19531_17370)
      (checked_append 17380 10 20
        partners19531_17380
        (checked_append 17390 10 10 partners19531_17390 partners19531_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19531_17410 partners19531_17420)
      (checked_append 17430 10 20
        partners19531_17430
        (checked_append 17440 10 10 partners19531_17440 partners19531_17450)))))

theorem coverRun19531 : (List.range' 19531 1).all checkCoverage=true :=
  cornerCoverage19531
set_option maxRecDepth 20000 in
theorem coverRun19532 : (List.range' 19532 16).all checkCoverage=true := indexed_coverage_range 19532 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19548 : (List.range' 19548 16).all checkCoverage=true := indexed_coverage_range 19548 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19564 : (List.range' 19564 5).all checkCoverage=true := indexed_coverage_range 19564 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19569_17365 : (List.range' 17365 5).all (neighborCheck 19569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19569_17370 : (List.range' 17370 10).all (neighborCheck 19569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19569_17380 : (List.range' 17380 10).all (neighborCheck 19569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19569_17390 : (List.range' 17390 10).all (neighborCheck 19569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19569_17400 : (List.range' 17400 10).all (neighborCheck 19569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19569_17410 : (List.range' 17410 10).all (neighborCheck 19569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19569_17420 : (List.range' 17420 10).all (neighborCheck 19569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19569_17430 : (List.range' 17430 10).all (neighborCheck 19569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19569_17440 : (List.range' 17440 10).all (neighborCheck 19569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19569_17450 : (List.range' 17450 10).all (neighborCheck 19569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19569 : (List.range' 19569 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19569 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19569_17365 partners19569_17370)
      (checked_append 17380 10 20
        partners19569_17380
        (checked_append 17390 10 10 partners19569_17390 partners19569_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19569_17410 partners19569_17420)
      (checked_append 17430 10 20
        partners19569_17430
        (checked_append 17440 10 10 partners19569_17440 partners19569_17450)))))

theorem coverRun19569 : (List.range' 19569 1).all checkCoverage=true :=
  cornerCoverage19569
set_option maxRecDepth 20000 in
theorem coverRun19570 : (List.range' 19570 2).all checkCoverage=true := indexed_coverage_range 19570 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19572_17365 : (List.range' 17365 5).all (neighborCheck 19572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19572_17370 : (List.range' 17370 10).all (neighborCheck 19572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19572_17380 : (List.range' 17380 10).all (neighborCheck 19572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19572_17390 : (List.range' 17390 10).all (neighborCheck 19572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19572_17400 : (List.range' 17400 10).all (neighborCheck 19572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19572_17410 : (List.range' 17410 10).all (neighborCheck 19572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19572_17420 : (List.range' 17420 10).all (neighborCheck 19572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19572_17430 : (List.range' 17430 10).all (neighborCheck 19572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19572_17440 : (List.range' 17440 10).all (neighborCheck 19572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19572_17450 : (List.range' 17450 10).all (neighborCheck 19572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19572 : (List.range' 19572 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19572 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19572_17365 partners19572_17370)
      (checked_append 17380 10 20
        partners19572_17380
        (checked_append 17390 10 10 partners19572_17390 partners19572_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19572_17410 partners19572_17420)
      (checked_append 17430 10 20
        partners19572_17430
        (checked_append 17440 10 10 partners19572_17440 partners19572_17450)))))

theorem coverRun19572 : (List.range' 19572 1).all checkCoverage=true :=
  cornerCoverage19572
set_option maxRecDepth 20000 in
theorem coverRun19573 : (List.range' 19573 2).all checkCoverage=true := indexed_coverage_range 19573 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19575_17365 : (List.range' 17365 5).all (neighborCheck 19575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19575_17370 : (List.range' 17370 10).all (neighborCheck 19575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19575_17380 : (List.range' 17380 10).all (neighborCheck 19575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19575_17390 : (List.range' 17390 10).all (neighborCheck 19575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19575_17400 : (List.range' 17400 10).all (neighborCheck 19575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19575_17410 : (List.range' 17410 10).all (neighborCheck 19575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19575_17420 : (List.range' 17420 10).all (neighborCheck 19575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19575_17430 : (List.range' 17430 10).all (neighborCheck 19575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19575_17440 : (List.range' 17440 10).all (neighborCheck 19575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19575_17450 : (List.range' 17450 10).all (neighborCheck 19575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19575 : (List.range' 19575 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19575 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19575_17365 partners19575_17370)
      (checked_append 17380 10 20
        partners19575_17380
        (checked_append 17390 10 10 partners19575_17390 partners19575_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19575_17410 partners19575_17420)
      (checked_append 17430 10 20
        partners19575_17430
        (checked_append 17440 10 10 partners19575_17440 partners19575_17450)))))

theorem coverRun19575 : (List.range' 19575 1).all checkCoverage=true :=
  cornerCoverage19575
set_option maxRecDepth 20000 in
theorem coverRun19576 : (List.range' 19576 2).all checkCoverage=true := indexed_coverage_range 19576 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19578_17365 : (List.range' 17365 5).all (neighborCheck 19578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19578_17370 : (List.range' 17370 10).all (neighborCheck 19578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19578_17380 : (List.range' 17380 10).all (neighborCheck 19578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19578_17390 : (List.range' 17390 10).all (neighborCheck 19578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19578_17400 : (List.range' 17400 10).all (neighborCheck 19578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19578_17410 : (List.range' 17410 10).all (neighborCheck 19578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19578_17420 : (List.range' 17420 10).all (neighborCheck 19578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19578_17430 : (List.range' 17430 10).all (neighborCheck 19578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19578_17440 : (List.range' 17440 10).all (neighborCheck 19578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19578_17450 : (List.range' 17450 10).all (neighborCheck 19578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19578 : (List.range' 19578 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19578 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19578_17365 partners19578_17370)
      (checked_append 17380 10 20
        partners19578_17380
        (checked_append 17390 10 10 partners19578_17390 partners19578_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19578_17410 partners19578_17420)
      (checked_append 17430 10 20
        partners19578_17430
        (checked_append 17440 10 10 partners19578_17440 partners19578_17450)))))

theorem coverRun19578 : (List.range' 19578 1).all checkCoverage=true :=
  cornerCoverage19578
set_option maxRecDepth 20000 in
theorem coverRun19579 : (List.range' 19579 2).all checkCoverage=true := indexed_coverage_range 19579 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar36_0 (a : Nat) (lo : 19440≤a) (hi : a<19581) : checkCoverage a=true := by
  by_cases s19548 : a<19548
  ·
    by_cases s19511 : a<19511
    ·
      by_cases s19472 : a<19472
      ·
        by_cases s19456 : a<19456
        ·
          exact List.all_eq_true.mp coverRun19440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19488 : a<19488
        ·
          exact List.all_eq_true.mp coverRun19472 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19504 : a<19504
          ·
            exact List.all_eq_true.mp coverRun19488 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19528 : a<19528
      ·
        by_cases s19512 : a<19512
        ·
          exact List.all_eq_true.mp coverRun19511 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19512 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19531 : a<19531
        ·
          exact List.all_eq_true.mp coverRun19528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19532 : a<19532
          ·
            exact List.all_eq_true.mp coverRun19531 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19532 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s19573 : a<19573
    ·
      by_cases s19569 : a<19569
      ·
        by_cases s19564 : a<19564
        ·
          exact List.all_eq_true.mp coverRun19548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19564 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19570 : a<19570
        ·
          exact List.all_eq_true.mp coverRun19569 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19572 : a<19572
          ·
            exact List.all_eq_true.mp coverRun19570 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19576 : a<19576
      ·
        by_cases s19575 : a<19575
        ·
          exact List.all_eq_true.mp coverRun19573 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19575 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19578 : a<19578
        ·
          exact List.all_eq_true.mp coverRun19576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s19579 : a<19579
          ·
            exact List.all_eq_true.mp coverRun19578 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun19579 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
