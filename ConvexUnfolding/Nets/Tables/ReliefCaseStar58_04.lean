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
private theorem partners31575_6570 : (List.range' 6570 5).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6575 : (List.range' 6575 5).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6580 : (List.range' 6580 5).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6585 : (List.range' 6585 5).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6590 : (List.range' 6590 5).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6595 : (List.range' 6595 6).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6601 : (List.range' 6601 10).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6611 : (List.range' 6611 10).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6621 : (List.range' 6621 10).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6631 : (List.range' 6631 10).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6641 : (List.range' 6641 10).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6651 : (List.range' 6651 10).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6661 : (List.range' 6661 10).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6671 : (List.range' 6671 10).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31575_6681 : (List.range' 6681 8).all (neighborCheck 31575)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31575 : (List.range' 31575 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31575 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31575_6570
        (checked_append 6575 5 5 partners31575_6575 partners31575_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31575_6585 partners31575_6590)
        (checked_append 6595 6 10 partners31575_6595 partners31575_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31575_6611 partners31575_6621)
        (checked_append 6631 10 10 partners31575_6631 partners31575_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31575_6651 partners31575_6661)
        (checked_append 6671 10 8 partners31575_6671 partners31575_6681)))))

theorem coverRun31575 : (List.range' 31575 1).all checkCoverage=true :=
  cornerCoverage31575
set_option maxRecDepth 20000 in
theorem coverRun31576 : (List.range' 31576 2).all checkCoverage=true := indexed_coverage_range 31576 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31578_6570 : (List.range' 6570 5).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6575 : (List.range' 6575 5).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6580 : (List.range' 6580 5).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6585 : (List.range' 6585 5).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6590 : (List.range' 6590 5).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6595 : (List.range' 6595 6).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6601 : (List.range' 6601 10).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6611 : (List.range' 6611 10).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6621 : (List.range' 6621 10).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6631 : (List.range' 6631 10).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6641 : (List.range' 6641 10).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6651 : (List.range' 6651 10).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6661 : (List.range' 6661 10).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6671 : (List.range' 6671 10).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31578_6681 : (List.range' 6681 8).all (neighborCheck 31578)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31578 : (List.range' 31578 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31578 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31578_6570
        (checked_append 6575 5 5 partners31578_6575 partners31578_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31578_6585 partners31578_6590)
        (checked_append 6595 6 10 partners31578_6595 partners31578_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31578_6611 partners31578_6621)
        (checked_append 6631 10 10 partners31578_6631 partners31578_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31578_6651 partners31578_6661)
        (checked_append 6671 10 8 partners31578_6671 partners31578_6681)))))

theorem coverRun31578 : (List.range' 31578 1).all checkCoverage=true :=
  cornerCoverage31578
set_option maxRecDepth 20000 in
theorem coverRun31579 : (List.range' 31579 2).all checkCoverage=true := indexed_coverage_range 31579 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31581_6570 : (List.range' 6570 5).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6575 : (List.range' 6575 5).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6580 : (List.range' 6580 5).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6585 : (List.range' 6585 5).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6590 : (List.range' 6590 5).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6595 : (List.range' 6595 6).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6601 : (List.range' 6601 10).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6611 : (List.range' 6611 10).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6621 : (List.range' 6621 10).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6631 : (List.range' 6631 10).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6641 : (List.range' 6641 10).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6651 : (List.range' 6651 10).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6661 : (List.range' 6661 10).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6671 : (List.range' 6671 10).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31581_6681 : (List.range' 6681 8).all (neighborCheck 31581)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31581 : (List.range' 31581 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31581 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31581_6570
        (checked_append 6575 5 5 partners31581_6575 partners31581_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31581_6585 partners31581_6590)
        (checked_append 6595 6 10 partners31581_6595 partners31581_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31581_6611 partners31581_6621)
        (checked_append 6631 10 10 partners31581_6631 partners31581_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31581_6651 partners31581_6661)
        (checked_append 6671 10 8 partners31581_6671 partners31581_6681)))))

theorem coverRun31581 : (List.range' 31581 1).all checkCoverage=true :=
  cornerCoverage31581
set_option maxRecDepth 20000 in
theorem coverRun31582 : (List.range' 31582 2).all checkCoverage=true := indexed_coverage_range 31582 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31584_6570 : (List.range' 6570 5).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6575 : (List.range' 6575 5).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6580 : (List.range' 6580 5).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6585 : (List.range' 6585 5).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6590 : (List.range' 6590 5).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6595 : (List.range' 6595 6).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6601 : (List.range' 6601 10).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6611 : (List.range' 6611 10).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6621 : (List.range' 6621 10).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6631 : (List.range' 6631 10).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6641 : (List.range' 6641 10).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6651 : (List.range' 6651 10).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6661 : (List.range' 6661 10).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6671 : (List.range' 6671 10).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31584_6681 : (List.range' 6681 8).all (neighborCheck 31584)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31584 : (List.range' 31584 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31584 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31584_6570
        (checked_append 6575 5 5 partners31584_6575 partners31584_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31584_6585 partners31584_6590)
        (checked_append 6595 6 10 partners31584_6595 partners31584_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31584_6611 partners31584_6621)
        (checked_append 6631 10 10 partners31584_6631 partners31584_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31584_6651 partners31584_6661)
        (checked_append 6671 10 8 partners31584_6671 partners31584_6681)))))

theorem coverRun31584 : (List.range' 31584 1).all checkCoverage=true :=
  cornerCoverage31584
set_option maxRecDepth 20000 in
theorem coverRun31585 : (List.range' 31585 2).all checkCoverage=true := indexed_coverage_range 31585 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar58_4 (a : Nat) (lo : 31575≤a) (hi : a<31587) : checkCoverage a=true := by
  by_cases s31581 : a<31581
  ·
    by_cases s31578 : a<31578
    ·
      by_cases s31576 : a<31576
      ·
        exact List.all_eq_true.mp coverRun31575 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31579 : a<31579
      ·
        exact List.all_eq_true.mp coverRun31578 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31579 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31584 : a<31584
    ·
      by_cases s31582 : a<31582
      ·
        exact List.all_eq_true.mp coverRun31581 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31582 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31585 : a<31585
      ·
        exact List.all_eq_true.mp coverRun31584 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31585 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
