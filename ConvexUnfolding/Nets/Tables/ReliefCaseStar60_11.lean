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
private theorem partners32547_10865 : (List.range' 10865 5).all (neighborCheck 32547)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32547_10870 : (List.range' 10870 5).all (neighborCheck 32547)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32547_10875 : (List.range' 10875 6).all (neighborCheck 32547)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32547_10881 : (List.range' 10881 2).all (neighborCheck 32547)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32547 : (List.range' 32547 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32547 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 10 8
    (checked_append 10865 5 5 partners32547_10865 partners32547_10870)
    (checked_append 10875 6 2 partners32547_10875 partners32547_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32548 : (List.range' 32548 2).all checkCoverage=true := indexed_coverage_range 32548 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32547 : (List.range' 32547 3).all checkCoverage=true :=
  (checked_append 32547 1 2 cornerCoverage32547 cornerBlock32548)
set_option maxRecDepth 20000 in
private theorem partners32550_10865 : (List.range' 10865 5).all (neighborCheck 32550)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32550_10870 : (List.range' 10870 5).all (neighborCheck 32550)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32550_10875 : (List.range' 10875 5).all (neighborCheck 32550)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32550_10880 : (List.range' 10880 3).all (neighborCheck 32550)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32550 : (List.range' 32550 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32550 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 10 8
    (checked_append 10865 5 5 partners32550_10865 partners32550_10870)
    (checked_append 10875 5 3 partners32550_10875 partners32550_10880)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32551 : (List.range' 32551 2).all checkCoverage=true := indexed_coverage_range 32551 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32550 : (List.range' 32550 3).all checkCoverage=true :=
  (checked_append 32550 1 2 cornerCoverage32550 cornerBlock32551)
set_option maxRecDepth 20000 in
private theorem partners32553_10865 : (List.range' 10865 5).all (neighborCheck 32553)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32553_10870 : (List.range' 10870 5).all (neighborCheck 32553)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32553_10875 : (List.range' 10875 5).all (neighborCheck 32553)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32553_10880 : (List.range' 10880 3).all (neighborCheck 32553)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32553 : (List.range' 32553 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32553 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 10 8
    (checked_append 10865 5 5 partners32553_10865 partners32553_10870)
    (checked_append 10875 5 3 partners32553_10875 partners32553_10880)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32554 : (List.range' 32554 2).all checkCoverage=true := indexed_coverage_range 32554 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32553 : (List.range' 32553 3).all checkCoverage=true :=
  (checked_append 32553 1 2 cornerCoverage32553 cornerBlock32554)
set_option maxRecDepth 20000 in
theorem coverRun32556 : (List.range' 32556 4).all checkCoverage=true := indexed_coverage_range 32556 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32560 : (List.range' 32560 5).all checkCoverage=true := indexed_coverage_range 32560 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32565 : (List.range' 32565 3).all checkCoverage=true := indexed_coverage_range 32565 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32568_10379 : (List.range' 10379 6).all (neighborCheck 32568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32568_10385 : (List.range' 10385 5).all (neighborCheck 32568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32568_10390 : (List.range' 10390 5).all (neighborCheck 32568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32568_10395 : (List.range' 10395 5).all (neighborCheck 32568)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32568 : (List.range' 32568 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32568 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 6 5 partners32568_10379 partners32568_10385)
    (checked_append 10390 5 5 partners32568_10390 partners32568_10395)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32569 : (List.range' 32569 1).all checkCoverage=true := indexed_coverage_range 32569 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32568 : (List.range' 32568 2).all checkCoverage=true :=
  (checked_append 32568 1 1 cornerCoverage32568 cornerBlock32569)
set_option maxRecDepth 20000 in
private theorem cornerBlock32570 : (List.range' 32570 1).all checkCoverage=true := indexed_coverage_range 32570 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32571_10379 : (List.range' 10379 5).all (neighborCheck 32571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32571_10384 : (List.range' 10384 6).all (neighborCheck 32571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32571_10390 : (List.range' 10390 5).all (neighborCheck 32571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32571_10395 : (List.range' 10395 5).all (neighborCheck 32571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32571 : (List.range' 32571 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32571 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 5 6 partners32571_10379 partners32571_10384)
    (checked_append 10390 5 5 partners32571_10390 partners32571_10395)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32572 : (List.range' 32572 1).all checkCoverage=true := indexed_coverage_range 32572 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32570 : (List.range' 32570 3).all checkCoverage=true :=
  (checked_append 32570 1 2
    cornerBlock32570
    (checked_append 32571 1 1 cornerCoverage32571 cornerBlock32572))
set_option maxRecDepth 20000 in
private theorem cornerBlock32573 : (List.range' 32573 1).all checkCoverage=true := indexed_coverage_range 32573 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32574_10379 : (List.range' 10379 5).all (neighborCheck 32574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32574_10384 : (List.range' 10384 6).all (neighborCheck 32574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32574_10390 : (List.range' 10390 5).all (neighborCheck 32574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32574_10395 : (List.range' 10395 5).all (neighborCheck 32574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32574 : (List.range' 32574 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32574 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 5 6 partners32574_10379 partners32574_10384)
    (checked_append 10390 5 5 partners32574_10390 partners32574_10395)))

theorem coverRun32573 : (List.range' 32573 2).all checkCoverage=true :=
  (checked_append 32573 1 1 cornerBlock32573 cornerCoverage32574)
set_option maxRecDepth 20000 in
private theorem partners32575_11255 : (List.range' 11255 6).all (neighborCheck 32575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32575_11261 : (List.range' 11261 5).all (neighborCheck 32575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32575_11266 : (List.range' 11266 2).all (neighborCheck 32575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32575 : (List.range' 32575 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32575 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 6 7
    partners32575_11255
    (checked_append 11261 5 2 partners32575_11261 partners32575_11266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32576 : (List.range' 32576 1).all checkCoverage=true := indexed_coverage_range 32576 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32575 : (List.range' 32575 2).all checkCoverage=true :=
  (checked_append 32575 1 1 cornerCoverage32575 cornerBlock32576)
set_option maxRecDepth 20000 in
private theorem partners32577_10379 : (List.range' 10379 5).all (neighborCheck 32577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32577_10384 : (List.range' 10384 6).all (neighborCheck 32577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32577_10390 : (List.range' 10390 5).all (neighborCheck 32577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32577_10395 : (List.range' 10395 5).all (neighborCheck 32577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32577 : (List.range' 32577 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32577 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 5 6 partners32577_10379 partners32577_10384)
    (checked_append 10390 5 5 partners32577_10390 partners32577_10395)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32578 : (List.range' 32578 1).all checkCoverage=true := indexed_coverage_range 32578 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32577 : (List.range' 32577 2).all checkCoverage=true :=
  (checked_append 32577 1 1 cornerCoverage32577 cornerBlock32578)
set_option maxRecDepth 20000 in
private theorem cornerBlock32579 : (List.range' 32579 1).all checkCoverage=true := indexed_coverage_range 32579 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32580_10379 : (List.range' 10379 5).all (neighborCheck 32580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32580_10384 : (List.range' 10384 6).all (neighborCheck 32580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32580_10390 : (List.range' 10390 5).all (neighborCheck 32580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32580_10395 : (List.range' 10395 5).all (neighborCheck 32580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32580 : (List.range' 32580 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32580 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 5 6 partners32580_10379 partners32580_10384)
    (checked_append 10390 5 5 partners32580_10390 partners32580_10395)))

theorem coverRun32579 : (List.range' 32579 2).all checkCoverage=true :=
  (checked_append 32579 1 1 cornerBlock32579 cornerCoverage32580)
set_option maxRecDepth 20000 in
private theorem partners32581_11637 : (List.range' 11637 6).all (neighborCheck 32581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32581_11643 : (List.range' 11643 5).all (neighborCheck 32581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32581_11648 : (List.range' 11648 5).all (neighborCheck 32581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32581_11653 : (List.range' 11653 2).all (neighborCheck 32581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32581 : (List.range' 32581 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32581 11637 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11637 11 7
    (checked_append 11637 6 5 partners32581_11637 partners32581_11643)
    (checked_append 11648 5 2 partners32581_11648 partners32581_11653)))

theorem coverRun32581 : (List.range' 32581 1).all checkCoverage=true :=
  cornerCoverage32581
set_option maxRecDepth 20000 in
private theorem partners32582_11255 : (List.range' 11255 6).all (neighborCheck 32582)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32582_11261 : (List.range' 11261 5).all (neighborCheck 32582)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32582_11266 : (List.range' 11266 2).all (neighborCheck 32582)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32582 : (List.range' 32582 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32582 11255 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11255 6 7
    partners32582_11255
    (checked_append 11261 5 2 partners32582_11261 partners32582_11266)))

theorem coverRun32582 : (List.range' 32582 1).all checkCoverage=true :=
  cornerCoverage32582
theorem coverageStar60_11 (a : Nat) (lo : 32547≤a) (hi : a<32583) : checkCoverage a=true := by
  by_cases s32570 : a<32570
  ·
    by_cases s32556 : a<32556
    ·
      by_cases s32550 : a<32550
      ·
        exact List.all_eq_true.mp coverRun32547 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32553 : a<32553
        ·
          exact List.all_eq_true.mp coverRun32550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32553 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32565 : a<32565
      ·
        by_cases s32560 : a<32560
        ·
          exact List.all_eq_true.mp coverRun32556 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32568 : a<32568
        ·
          exact List.all_eq_true.mp coverRun32565 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32568 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32577 : a<32577
    ·
      by_cases s32573 : a<32573
      ·
        exact List.all_eq_true.mp coverRun32570 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32575 : a<32575
        ·
          exact List.all_eq_true.mp coverRun32573 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32575 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32581 : a<32581
      ·
        by_cases s32579 : a<32579
        ·
          exact List.all_eq_true.mp coverRun32577 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32579 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32582 : a<32582
        ·
          exact List.all_eq_true.mp coverRun32581 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32582 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
