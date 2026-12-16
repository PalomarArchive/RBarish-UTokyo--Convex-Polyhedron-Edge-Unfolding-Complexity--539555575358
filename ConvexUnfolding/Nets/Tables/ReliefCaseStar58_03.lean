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
private theorem partners31563_6570 : (List.range' 6570 5).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6575 : (List.range' 6575 5).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6580 : (List.range' 6580 5).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6585 : (List.range' 6585 5).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6590 : (List.range' 6590 5).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6595 : (List.range' 6595 6).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6601 : (List.range' 6601 10).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6611 : (List.range' 6611 10).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6621 : (List.range' 6621 10).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6631 : (List.range' 6631 10).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6641 : (List.range' 6641 10).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6651 : (List.range' 6651 10).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6661 : (List.range' 6661 10).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6671 : (List.range' 6671 10).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31563_6681 : (List.range' 6681 8).all (neighborCheck 31563)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31563 : (List.range' 31563 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31563 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31563_6570
        (checked_append 6575 5 5 partners31563_6575 partners31563_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31563_6585 partners31563_6590)
        (checked_append 6595 6 10 partners31563_6595 partners31563_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31563_6611 partners31563_6621)
        (checked_append 6631 10 10 partners31563_6631 partners31563_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31563_6651 partners31563_6661)
        (checked_append 6671 10 8 partners31563_6671 partners31563_6681)))))

theorem coverRun31563 : (List.range' 31563 1).all checkCoverage=true :=
  cornerCoverage31563
set_option maxRecDepth 20000 in
theorem coverRun31564 : (List.range' 31564 2).all checkCoverage=true := indexed_coverage_range 31564 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31566_6570 : (List.range' 6570 5).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6575 : (List.range' 6575 5).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6580 : (List.range' 6580 5).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6585 : (List.range' 6585 5).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6590 : (List.range' 6590 5).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6595 : (List.range' 6595 6).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6601 : (List.range' 6601 10).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6611 : (List.range' 6611 10).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6621 : (List.range' 6621 10).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6631 : (List.range' 6631 10).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6641 : (List.range' 6641 10).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6651 : (List.range' 6651 10).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6661 : (List.range' 6661 10).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6671 : (List.range' 6671 10).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31566_6681 : (List.range' 6681 8).all (neighborCheck 31566)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31566 : (List.range' 31566 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31566 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31566_6570
        (checked_append 6575 5 5 partners31566_6575 partners31566_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31566_6585 partners31566_6590)
        (checked_append 6595 6 10 partners31566_6595 partners31566_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31566_6611 partners31566_6621)
        (checked_append 6631 10 10 partners31566_6631 partners31566_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31566_6651 partners31566_6661)
        (checked_append 6671 10 8 partners31566_6671 partners31566_6681)))))

theorem coverRun31566 : (List.range' 31566 1).all checkCoverage=true :=
  cornerCoverage31566
set_option maxRecDepth 20000 in
theorem coverRun31567 : (List.range' 31567 2).all checkCoverage=true := indexed_coverage_range 31567 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31569_6570 : (List.range' 6570 5).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6575 : (List.range' 6575 5).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6580 : (List.range' 6580 5).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6585 : (List.range' 6585 5).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6590 : (List.range' 6590 5).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6595 : (List.range' 6595 6).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6601 : (List.range' 6601 10).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6611 : (List.range' 6611 10).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6621 : (List.range' 6621 10).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6631 : (List.range' 6631 10).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6641 : (List.range' 6641 10).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6651 : (List.range' 6651 10).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6661 : (List.range' 6661 10).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6671 : (List.range' 6671 10).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31569_6681 : (List.range' 6681 8).all (neighborCheck 31569)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31569 : (List.range' 31569 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31569 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31569_6570
        (checked_append 6575 5 5 partners31569_6575 partners31569_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31569_6585 partners31569_6590)
        (checked_append 6595 6 10 partners31569_6595 partners31569_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31569_6611 partners31569_6621)
        (checked_append 6631 10 10 partners31569_6631 partners31569_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31569_6651 partners31569_6661)
        (checked_append 6671 10 8 partners31569_6671 partners31569_6681)))))

theorem coverRun31569 : (List.range' 31569 1).all checkCoverage=true :=
  cornerCoverage31569
set_option maxRecDepth 20000 in
theorem coverRun31570 : (List.range' 31570 2).all checkCoverage=true := indexed_coverage_range 31570 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31572_6570 : (List.range' 6570 5).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6575 : (List.range' 6575 5).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6580 : (List.range' 6580 5).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6585 : (List.range' 6585 5).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6590 : (List.range' 6590 5).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6595 : (List.range' 6595 6).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6601 : (List.range' 6601 10).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6611 : (List.range' 6611 10).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6621 : (List.range' 6621 10).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6631 : (List.range' 6631 10).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6641 : (List.range' 6641 10).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6651 : (List.range' 6651 10).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6661 : (List.range' 6661 10).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6671 : (List.range' 6671 10).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31572_6681 : (List.range' 6681 8).all (neighborCheck 31572)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31572 : (List.range' 31572 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31572 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31572_6570
        (checked_append 6575 5 5 partners31572_6575 partners31572_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31572_6585 partners31572_6590)
        (checked_append 6595 6 10 partners31572_6595 partners31572_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31572_6611 partners31572_6621)
        (checked_append 6631 10 10 partners31572_6631 partners31572_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31572_6651 partners31572_6661)
        (checked_append 6671 10 8 partners31572_6671 partners31572_6681)))))

theorem coverRun31572 : (List.range' 31572 1).all checkCoverage=true :=
  cornerCoverage31572
set_option maxRecDepth 20000 in
theorem coverRun31573 : (List.range' 31573 2).all checkCoverage=true := indexed_coverage_range 31573 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar58_3 (a : Nat) (lo : 31563≤a) (hi : a<31575) : checkCoverage a=true := by
  by_cases s31569 : a<31569
  ·
    by_cases s31566 : a<31566
    ·
      by_cases s31564 : a<31564
      ·
        exact List.all_eq_true.mp coverRun31563 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31564 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31567 : a<31567
      ·
        exact List.all_eq_true.mp coverRun31566 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31567 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31572 : a<31572
    ·
      by_cases s31570 : a<31570
      ·
        exact List.all_eq_true.mp coverRun31569 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31570 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31573 : a<31573
      ·
        exact List.all_eq_true.mp coverRun31572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31573 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
