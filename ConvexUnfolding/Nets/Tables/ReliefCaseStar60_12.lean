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
private theorem partners32583_10379 : (List.range' 10379 5).all (neighborCheck 32583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32583_10384 : (List.range' 10384 6).all (neighborCheck 32583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32583_10390 : (List.range' 10390 5).all (neighborCheck 32583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32583_10395 : (List.range' 10395 5).all (neighborCheck 32583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32583 : (List.range' 32583 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32583 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 5 6 partners32583_10379 partners32583_10384)
    (checked_append 10390 5 5 partners32583_10390 partners32583_10395)))

theorem coverRun32583 : (List.range' 32583 1).all checkCoverage=true :=
  cornerCoverage32583
set_option maxRecDepth 20000 in
theorem coverRun32584 : (List.range' 32584 2).all checkCoverage=true := indexed_coverage_range 32584 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32586_10379 : (List.range' 10379 5).all (neighborCheck 32586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32586_10384 : (List.range' 10384 5).all (neighborCheck 32586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32586_10389 : (List.range' 10389 6).all (neighborCheck 32586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32586_10395 : (List.range' 10395 5).all (neighborCheck 32586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32586 : (List.range' 32586 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32586 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 10 11
    (checked_append 10379 5 5 partners32586_10379 partners32586_10384)
    (checked_append 10389 6 5 partners32586_10389 partners32586_10395)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32587 : (List.range' 32587 1).all checkCoverage=true := indexed_coverage_range 32587 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32586 : (List.range' 32586 2).all checkCoverage=true :=
  (checked_append 32586 1 1 cornerCoverage32586 cornerBlock32587)
set_option maxRecDepth 20000 in
private theorem cornerBlock32588 : (List.range' 32588 1).all checkCoverage=true := indexed_coverage_range 32588 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32589_10379 : (List.range' 10379 5).all (neighborCheck 32589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32589_10384 : (List.range' 10384 5).all (neighborCheck 32589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32589_10389 : (List.range' 10389 6).all (neighborCheck 32589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32589_10395 : (List.range' 10395 5).all (neighborCheck 32589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32589 : (List.range' 32589 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32589 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 10 11
    (checked_append 10379 5 5 partners32589_10379 partners32589_10384)
    (checked_append 10389 6 5 partners32589_10389 partners32589_10395)))

theorem coverRun32588 : (List.range' 32588 2).all checkCoverage=true :=
  (checked_append 32588 1 1 cornerBlock32588 cornerCoverage32589)
set_option maxRecDepth 20000 in
theorem coverRun32590 : (List.range' 32590 2).all checkCoverage=true := indexed_coverage_range 32590 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32592_10379 : (List.range' 10379 5).all (neighborCheck 32592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32592_10384 : (List.range' 10384 5).all (neighborCheck 32592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32592_10389 : (List.range' 10389 6).all (neighborCheck 32592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32592_10395 : (List.range' 10395 5).all (neighborCheck 32592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32592 : (List.range' 32592 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32592 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 10 11
    (checked_append 10379 5 5 partners32592_10379 partners32592_10384)
    (checked_append 10389 6 5 partners32592_10389 partners32592_10395)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32593 : (List.range' 32593 2).all checkCoverage=true := indexed_coverage_range 32593 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32592 : (List.range' 32592 3).all checkCoverage=true :=
  (checked_append 32592 1 2 cornerCoverage32592 cornerBlock32593)
set_option maxRecDepth 20000 in
private theorem partners32595_10379 : (List.range' 10379 5).all (neighborCheck 32595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32595_10384 : (List.range' 10384 5).all (neighborCheck 32595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32595_10389 : (List.range' 10389 6).all (neighborCheck 32595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32595_10395 : (List.range' 10395 5).all (neighborCheck 32595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32595 : (List.range' 32595 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32595 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 10 11
    (checked_append 10379 5 5 partners32595_10379 partners32595_10384)
    (checked_append 10389 6 5 partners32595_10389 partners32595_10395)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32596 : (List.range' 32596 2).all checkCoverage=true := indexed_coverage_range 32596 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32595 : (List.range' 32595 3).all checkCoverage=true :=
  (checked_append 32595 1 2 cornerCoverage32595 cornerBlock32596)
set_option maxRecDepth 20000 in
private theorem partners32598_10379 : (List.range' 10379 5).all (neighborCheck 32598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32598_10384 : (List.range' 10384 5).all (neighborCheck 32598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32598_10389 : (List.range' 10389 6).all (neighborCheck 32598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32598_10395 : (List.range' 10395 5).all (neighborCheck 32598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32598 : (List.range' 32598 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32598 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 10 11
    (checked_append 10379 5 5 partners32598_10379 partners32598_10384)
    (checked_append 10389 6 5 partners32598_10389 partners32598_10395)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32599 : (List.range' 32599 2).all checkCoverage=true := indexed_coverage_range 32599 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32598 : (List.range' 32598 3).all checkCoverage=true :=
  (checked_append 32598 1 2 cornerCoverage32598 cornerBlock32599)
set_option maxRecDepth 20000 in
private theorem partners32601_10379 : (List.range' 10379 5).all (neighborCheck 32601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32601_10384 : (List.range' 10384 5).all (neighborCheck 32601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32601_10389 : (List.range' 10389 5).all (neighborCheck 32601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32601_10394 : (List.range' 10394 6).all (neighborCheck 32601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32601 : (List.range' 32601 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32601 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 10 11
    (checked_append 10379 5 5 partners32601_10379 partners32601_10384)
    (checked_append 10389 5 6 partners32601_10389 partners32601_10394)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32602 : (List.range' 32602 2).all checkCoverage=true := indexed_coverage_range 32602 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32601 : (List.range' 32601 3).all checkCoverage=true :=
  (checked_append 32601 1 2 cornerCoverage32601 cornerBlock32602)
set_option maxRecDepth 20000 in
private theorem partners32604_10379 : (List.range' 10379 5).all (neighborCheck 32604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32604_10384 : (List.range' 10384 5).all (neighborCheck 32604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32604_10389 : (List.range' 10389 5).all (neighborCheck 32604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32604_10394 : (List.range' 10394 6).all (neighborCheck 32604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32604 : (List.range' 32604 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32604 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 10 11
    (checked_append 10379 5 5 partners32604_10379 partners32604_10384)
    (checked_append 10389 5 6 partners32604_10389 partners32604_10394)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32605 : (List.range' 32605 1).all checkCoverage=true := indexed_coverage_range 32605 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32604 : (List.range' 32604 2).all checkCoverage=true :=
  (checked_append 32604 1 1 cornerCoverage32604 cornerBlock32605)
set_option maxRecDepth 20000 in
private theorem cornerBlock32606 : (List.range' 32606 1).all checkCoverage=true := indexed_coverage_range 32606 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32607_10379 : (List.range' 10379 5).all (neighborCheck 32607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32607_10384 : (List.range' 10384 5).all (neighborCheck 32607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32607_10389 : (List.range' 10389 5).all (neighborCheck 32607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32607_10394 : (List.range' 10394 6).all (neighborCheck 32607)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32607 : (List.range' 32607 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32607 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 10 11
    (checked_append 10379 5 5 partners32607_10379 partners32607_10384)
    (checked_append 10389 5 6 partners32607_10389 partners32607_10394)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32608 : (List.range' 32608 1).all checkCoverage=true := indexed_coverage_range 32608 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32606 : (List.range' 32606 3).all checkCoverage=true :=
  (checked_append 32606 1 2
    cornerBlock32606
    (checked_append 32607 1 1 cornerCoverage32607 cornerBlock32608))
set_option maxRecDepth 20000 in
private theorem cornerBlock32609 : (List.range' 32609 1).all checkCoverage=true := indexed_coverage_range 32609 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32610_10379 : (List.range' 10379 5).all (neighborCheck 32610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32610_10384 : (List.range' 10384 5).all (neighborCheck 32610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32610_10389 : (List.range' 10389 5).all (neighborCheck 32610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32610_10394 : (List.range' 10394 6).all (neighborCheck 32610)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32610 : (List.range' 32610 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32610 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 10 11
    (checked_append 10379 5 5 partners32610_10379 partners32610_10384)
    (checked_append 10389 5 6 partners32610_10389 partners32610_10394)))

theorem coverRun32609 : (List.range' 32609 2).all checkCoverage=true :=
  (checked_append 32609 1 1 cornerBlock32609 cornerCoverage32610)
set_option maxRecDepth 20000 in
private theorem cornerBlock32611 : (List.range' 32611 2).all checkCoverage=true := indexed_coverage_range 32611 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32613_10379 : (List.range' 10379 5).all (neighborCheck 32613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32613_10384 : (List.range' 10384 5).all (neighborCheck 32613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32613_10389 : (List.range' 10389 5).all (neighborCheck 32613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32613_10394 : (List.range' 10394 6).all (neighborCheck 32613)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32613 : (List.range' 32613 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32613 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 10 11
    (checked_append 10379 5 5 partners32613_10379 partners32613_10384)
    (checked_append 10389 5 6 partners32613_10389 partners32613_10394)))

theorem coverRun32611 : (List.range' 32611 3).all checkCoverage=true :=
  (checked_append 32611 2 1 cornerBlock32611 cornerCoverage32613)
set_option maxRecDepth 20000 in
private theorem cornerBlock32614 : (List.range' 32614 1).all checkCoverage=true := indexed_coverage_range 32614 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32615_11637 : (List.range' 11637 6).all (neighborCheck 32615)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32615_11643 : (List.range' 11643 5).all (neighborCheck 32615)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32615_11648 : (List.range' 11648 5).all (neighborCheck 32615)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32615_11653 : (List.range' 11653 2).all (neighborCheck 32615)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32615 : (List.range' 32615 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32615 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 6 5 partners32615_11637 partners32615_11643)
    (checked_append 11648 5 2 partners32615_11648 partners32615_11653)))

theorem coverRun32614 : (List.range' 32614 2).all checkCoverage=true :=
  (checked_append 32614 1 1 cornerBlock32614 cornerCoverage32615)
theorem coverageStar60_12 (a : Nat) (lo : 32583≤a) (hi : a<32616) : checkCoverage a=true := by
  by_cases s32598 : a<32598
  ·
    by_cases s32588 : a<32588
    ·
      by_cases s32584 : a<32584
      ·
        exact List.all_eq_true.mp coverRun32583 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32586 : a<32586
        ·
          exact List.all_eq_true.mp coverRun32584 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32592 : a<32592
      ·
        by_cases s32590 : a<32590
        ·
          exact List.all_eq_true.mp coverRun32588 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32590 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32595 : a<32595
        ·
          exact List.all_eq_true.mp coverRun32592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32595 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32606 : a<32606
    ·
      by_cases s32601 : a<32601
      ·
        exact List.all_eq_true.mp coverRun32598 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32604 : a<32604
        ·
          exact List.all_eq_true.mp coverRun32601 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32604 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32611 : a<32611
      ·
        by_cases s32609 : a<32609
        ·
          exact List.all_eq_true.mp coverRun32606 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32609 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32614 : a<32614
        ·
          exact List.all_eq_true.mp coverRun32611 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32614 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
