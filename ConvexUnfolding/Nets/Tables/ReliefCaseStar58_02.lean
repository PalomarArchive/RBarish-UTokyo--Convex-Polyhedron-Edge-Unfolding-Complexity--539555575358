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
private theorem partners31551_6570 : (List.range' 6570 5).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6575 : (List.range' 6575 5).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6580 : (List.range' 6580 5).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6585 : (List.range' 6585 5).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6590 : (List.range' 6590 5).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6595 : (List.range' 6595 6).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6601 : (List.range' 6601 10).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6611 : (List.range' 6611 10).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6621 : (List.range' 6621 10).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6631 : (List.range' 6631 10).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6641 : (List.range' 6641 10).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6651 : (List.range' 6651 10).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6661 : (List.range' 6661 10).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6671 : (List.range' 6671 10).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31551_6681 : (List.range' 6681 8).all (neighborCheck 31551)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31551 : (List.range' 31551 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31551 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31551_6570
        (checked_append 6575 5 5 partners31551_6575 partners31551_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31551_6585 partners31551_6590)
        (checked_append 6595 6 10 partners31551_6595 partners31551_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31551_6611 partners31551_6621)
        (checked_append 6631 10 10 partners31551_6631 partners31551_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31551_6651 partners31551_6661)
        (checked_append 6671 10 8 partners31551_6671 partners31551_6681)))))

theorem coverRun31551 : (List.range' 31551 1).all checkCoverage=true :=
  cornerCoverage31551
set_option maxRecDepth 20000 in
theorem coverRun31552 : (List.range' 31552 2).all checkCoverage=true := indexed_coverage_range 31552 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31554_6570 : (List.range' 6570 5).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6575 : (List.range' 6575 5).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6580 : (List.range' 6580 5).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6585 : (List.range' 6585 5).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6590 : (List.range' 6590 5).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6595 : (List.range' 6595 6).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6601 : (List.range' 6601 10).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6611 : (List.range' 6611 10).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6621 : (List.range' 6621 10).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6631 : (List.range' 6631 10).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6641 : (List.range' 6641 10).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6651 : (List.range' 6651 10).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6661 : (List.range' 6661 10).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6671 : (List.range' 6671 10).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31554_6681 : (List.range' 6681 8).all (neighborCheck 31554)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31554 : (List.range' 31554 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31554 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31554_6570
        (checked_append 6575 5 5 partners31554_6575 partners31554_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31554_6585 partners31554_6590)
        (checked_append 6595 6 10 partners31554_6595 partners31554_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31554_6611 partners31554_6621)
        (checked_append 6631 10 10 partners31554_6631 partners31554_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31554_6651 partners31554_6661)
        (checked_append 6671 10 8 partners31554_6671 partners31554_6681)))))

theorem coverRun31554 : (List.range' 31554 1).all checkCoverage=true :=
  cornerCoverage31554
set_option maxRecDepth 20000 in
theorem coverRun31555 : (List.range' 31555 2).all checkCoverage=true := indexed_coverage_range 31555 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31557_6570 : (List.range' 6570 5).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6575 : (List.range' 6575 5).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6580 : (List.range' 6580 5).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6585 : (List.range' 6585 5).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6590 : (List.range' 6590 5).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6595 : (List.range' 6595 6).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6601 : (List.range' 6601 10).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6611 : (List.range' 6611 10).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6621 : (List.range' 6621 10).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6631 : (List.range' 6631 10).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6641 : (List.range' 6641 10).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6651 : (List.range' 6651 10).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6661 : (List.range' 6661 10).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6671 : (List.range' 6671 10).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31557_6681 : (List.range' 6681 8).all (neighborCheck 31557)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31557 : (List.range' 31557 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31557 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31557_6570
        (checked_append 6575 5 5 partners31557_6575 partners31557_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31557_6585 partners31557_6590)
        (checked_append 6595 6 10 partners31557_6595 partners31557_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31557_6611 partners31557_6621)
        (checked_append 6631 10 10 partners31557_6631 partners31557_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31557_6651 partners31557_6661)
        (checked_append 6671 10 8 partners31557_6671 partners31557_6681)))))

theorem coverRun31557 : (List.range' 31557 1).all checkCoverage=true :=
  cornerCoverage31557
set_option maxRecDepth 20000 in
theorem coverRun31558 : (List.range' 31558 2).all checkCoverage=true := indexed_coverage_range 31558 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31560_6570 : (List.range' 6570 5).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6575 : (List.range' 6575 5).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6580 : (List.range' 6580 5).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6585 : (List.range' 6585 5).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6590 : (List.range' 6590 5).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6595 : (List.range' 6595 6).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6601 : (List.range' 6601 10).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6611 : (List.range' 6611 10).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6621 : (List.range' 6621 10).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6631 : (List.range' 6631 10).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6641 : (List.range' 6641 10).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6651 : (List.range' 6651 10).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6661 : (List.range' 6661 10).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6671 : (List.range' 6671 10).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31560_6681 : (List.range' 6681 8).all (neighborCheck 31560)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31560 : (List.range' 31560 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31560 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31560_6570
        (checked_append 6575 5 5 partners31560_6575 partners31560_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31560_6585 partners31560_6590)
        (checked_append 6595 6 10 partners31560_6595 partners31560_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31560_6611 partners31560_6621)
        (checked_append 6631 10 10 partners31560_6631 partners31560_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31560_6651 partners31560_6661)
        (checked_append 6671 10 8 partners31560_6671 partners31560_6681)))))

theorem coverRun31560 : (List.range' 31560 1).all checkCoverage=true :=
  cornerCoverage31560
set_option maxRecDepth 20000 in
theorem coverRun31561 : (List.range' 31561 2).all checkCoverage=true := indexed_coverage_range 31561 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar58_2 (a : Nat) (lo : 31551≤a) (hi : a<31563) : checkCoverage a=true := by
  by_cases s31557 : a<31557
  ·
    by_cases s31554 : a<31554
    ·
      by_cases s31552 : a<31552
      ·
        exact List.all_eq_true.mp coverRun31551 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31555 : a<31555
      ·
        exact List.all_eq_true.mp coverRun31554 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31555 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31560 : a<31560
    ·
      by_cases s31558 : a<31558
      ·
        exact List.all_eq_true.mp coverRun31557 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31558 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31561 : a<31561
      ·
        exact List.all_eq_true.mp coverRun31560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31561 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
