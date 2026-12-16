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
private theorem partners19581_17365 : (List.range' 17365 5).all (neighborCheck 19581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19581_17370 : (List.range' 17370 10).all (neighborCheck 19581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19581_17380 : (List.range' 17380 10).all (neighborCheck 19581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19581_17390 : (List.range' 17390 10).all (neighborCheck 19581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19581_17400 : (List.range' 17400 10).all (neighborCheck 19581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19581_17410 : (List.range' 17410 10).all (neighborCheck 19581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19581_17420 : (List.range' 17420 10).all (neighborCheck 19581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19581_17430 : (List.range' 17430 10).all (neighborCheck 19581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19581_17440 : (List.range' 17440 10).all (neighborCheck 19581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19581_17450 : (List.range' 17450 10).all (neighborCheck 19581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19581 : (List.range' 19581 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19581 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19581_17365 partners19581_17370)
      (checked_append 17380 10 20
        partners19581_17380
        (checked_append 17390 10 10 partners19581_17390 partners19581_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19581_17410 partners19581_17420)
      (checked_append 17430 10 20
        partners19581_17430
        (checked_append 17440 10 10 partners19581_17440 partners19581_17450)))))

theorem coverRun19581 : (List.range' 19581 1).all checkCoverage=true :=
  cornerCoverage19581
set_option maxRecDepth 20000 in
theorem coverRun19582 : (List.range' 19582 2).all checkCoverage=true := indexed_coverage_range 19582 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19584_17365 : (List.range' 17365 5).all (neighborCheck 19584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19584_17370 : (List.range' 17370 10).all (neighborCheck 19584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19584_17380 : (List.range' 17380 10).all (neighborCheck 19584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19584_17390 : (List.range' 17390 10).all (neighborCheck 19584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19584_17400 : (List.range' 17400 10).all (neighborCheck 19584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19584_17410 : (List.range' 17410 10).all (neighborCheck 19584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19584_17420 : (List.range' 17420 10).all (neighborCheck 19584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19584_17430 : (List.range' 17430 10).all (neighborCheck 19584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19584_17440 : (List.range' 17440 10).all (neighborCheck 19584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19584_17450 : (List.range' 17450 10).all (neighborCheck 19584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19584 : (List.range' 19584 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19584 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19584_17365 partners19584_17370)
      (checked_append 17380 10 20
        partners19584_17380
        (checked_append 17390 10 10 partners19584_17390 partners19584_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19584_17410 partners19584_17420)
      (checked_append 17430 10 20
        partners19584_17430
        (checked_append 17440 10 10 partners19584_17440 partners19584_17450)))))

theorem coverRun19584 : (List.range' 19584 1).all checkCoverage=true :=
  cornerCoverage19584
set_option maxRecDepth 20000 in
theorem coverRun19585 : (List.range' 19585 2).all checkCoverage=true := indexed_coverage_range 19585 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19587_17365 : (List.range' 17365 5).all (neighborCheck 19587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19587_17370 : (List.range' 17370 10).all (neighborCheck 19587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19587_17380 : (List.range' 17380 10).all (neighborCheck 19587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19587_17390 : (List.range' 17390 10).all (neighborCheck 19587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19587_17400 : (List.range' 17400 10).all (neighborCheck 19587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19587_17410 : (List.range' 17410 10).all (neighborCheck 19587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19587_17420 : (List.range' 17420 10).all (neighborCheck 19587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19587_17430 : (List.range' 17430 10).all (neighborCheck 19587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19587_17440 : (List.range' 17440 10).all (neighborCheck 19587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19587_17450 : (List.range' 17450 10).all (neighborCheck 19587)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19587 : (List.range' 19587 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19587 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19587_17365 partners19587_17370)
      (checked_append 17380 10 20
        partners19587_17380
        (checked_append 17390 10 10 partners19587_17390 partners19587_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19587_17410 partners19587_17420)
      (checked_append 17430 10 20
        partners19587_17430
        (checked_append 17440 10 10 partners19587_17440 partners19587_17450)))))

theorem coverRun19587 : (List.range' 19587 1).all checkCoverage=true :=
  cornerCoverage19587
set_option maxRecDepth 20000 in
theorem coverRun19588 : (List.range' 19588 2).all checkCoverage=true := indexed_coverage_range 19588 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19590_17365 : (List.range' 17365 5).all (neighborCheck 19590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19590_17370 : (List.range' 17370 10).all (neighborCheck 19590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19590_17380 : (List.range' 17380 10).all (neighborCheck 19590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19590_17390 : (List.range' 17390 10).all (neighborCheck 19590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19590_17400 : (List.range' 17400 10).all (neighborCheck 19590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19590_17410 : (List.range' 17410 10).all (neighborCheck 19590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19590_17420 : (List.range' 17420 10).all (neighborCheck 19590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19590_17430 : (List.range' 17430 10).all (neighborCheck 19590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19590_17440 : (List.range' 17440 10).all (neighborCheck 19590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19590_17450 : (List.range' 17450 10).all (neighborCheck 19590)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19590 : (List.range' 19590 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19590 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19590_17365 partners19590_17370)
      (checked_append 17380 10 20
        partners19590_17380
        (checked_append 17390 10 10 partners19590_17390 partners19590_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19590_17410 partners19590_17420)
      (checked_append 17430 10 20
        partners19590_17430
        (checked_append 17440 10 10 partners19590_17440 partners19590_17450)))))

theorem coverRun19590 : (List.range' 19590 1).all checkCoverage=true :=
  cornerCoverage19590
set_option maxRecDepth 20000 in
theorem coverRun19591 : (List.range' 19591 2).all checkCoverage=true := indexed_coverage_range 19591 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19593_17365 : (List.range' 17365 5).all (neighborCheck 19593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19593_17370 : (List.range' 17370 10).all (neighborCheck 19593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19593_17380 : (List.range' 17380 10).all (neighborCheck 19593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19593_17390 : (List.range' 17390 10).all (neighborCheck 19593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19593_17400 : (List.range' 17400 10).all (neighborCheck 19593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19593_17410 : (List.range' 17410 10).all (neighborCheck 19593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19593_17420 : (List.range' 17420 10).all (neighborCheck 19593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19593_17430 : (List.range' 17430 10).all (neighborCheck 19593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19593_17440 : (List.range' 17440 10).all (neighborCheck 19593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19593_17450 : (List.range' 17450 10).all (neighborCheck 19593)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19593 : (List.range' 19593 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19593 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19593_17365 partners19593_17370)
      (checked_append 17380 10 20
        partners19593_17380
        (checked_append 17390 10 10 partners19593_17390 partners19593_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19593_17410 partners19593_17420)
      (checked_append 17430 10 20
        partners19593_17430
        (checked_append 17440 10 10 partners19593_17440 partners19593_17450)))))

theorem coverRun19593 : (List.range' 19593 1).all checkCoverage=true :=
  cornerCoverage19593
set_option maxRecDepth 20000 in
theorem coverRun19594 : (List.range' 19594 2).all checkCoverage=true := indexed_coverage_range 19594 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners19596_17365 : (List.range' 17365 5).all (neighborCheck 19596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19596_17370 : (List.range' 17370 10).all (neighborCheck 19596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19596_17380 : (List.range' 17380 10).all (neighborCheck 19596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19596_17390 : (List.range' 17390 10).all (neighborCheck 19596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19596_17400 : (List.range' 17400 10).all (neighborCheck 19596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19596_17410 : (List.range' 17410 10).all (neighborCheck 19596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19596_17420 : (List.range' 17420 10).all (neighborCheck 19596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19596_17430 : (List.range' 17430 10).all (neighborCheck 19596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19596_17440 : (List.range' 17440 10).all (neighborCheck 19596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners19596_17450 : (List.range' 17450 10).all (neighborCheck 19596)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage19596 : (List.range' 19596 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 19596 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners19596_17365 partners19596_17370)
      (checked_append 17380 10 20
        partners19596_17380
        (checked_append 17390 10 10 partners19596_17390 partners19596_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners19596_17410 partners19596_17420)
      (checked_append 17430 10 20
        partners19596_17430
        (checked_append 17440 10 10 partners19596_17440 partners19596_17450)))))

theorem coverRun19596 : (List.range' 19596 1).all checkCoverage=true :=
  cornerCoverage19596
set_option maxRecDepth 20000 in
theorem coverRun19597 : (List.range' 19597 2).all checkCoverage=true := indexed_coverage_range 19597 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar36_1 (a : Nat) (lo : 19581≤a) (hi : a<19599) : checkCoverage a=true := by
  by_cases s19590 : a<19590
  ·
    by_cases s19585 : a<19585
    ·
      by_cases s19582 : a<19582
      ·
        exact List.all_eq_true.mp coverRun19581 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19584 : a<19584
        ·
          exact List.all_eq_true.mp coverRun19582 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19584 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19587 : a<19587
      ·
        exact List.all_eq_true.mp coverRun19585 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19588 : a<19588
        ·
          exact List.all_eq_true.mp coverRun19587 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19588 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s19594 : a<19594
    ·
      by_cases s19591 : a<19591
      ·
        exact List.all_eq_true.mp coverRun19590 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19593 : a<19593
        ·
          exact List.all_eq_true.mp coverRun19591 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19593 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19596 : a<19596
      ·
        exact List.all_eq_true.mp coverRun19594 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19597 : a<19597
        ·
          exact List.all_eq_true.mp coverRun19596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun19597 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
