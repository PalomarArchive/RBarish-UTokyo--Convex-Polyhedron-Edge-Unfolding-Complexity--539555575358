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
private theorem partners26583_6570 : (List.range' 6570 5).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6575 : (List.range' 6575 5).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6580 : (List.range' 6580 5).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6585 : (List.range' 6585 5).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6590 : (List.range' 6590 5).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6595 : (List.range' 6595 7).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6602 : (List.range' 6602 10).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6612 : (List.range' 6612 10).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6622 : (List.range' 6622 10).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6632 : (List.range' 6632 10).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6642 : (List.range' 6642 10).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6652 : (List.range' 6652 10).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6662 : (List.range' 6662 10).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6672 : (List.range' 6672 10).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26583_6682 : (List.range' 6682 7).all (neighborCheck 26583)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26583 : (List.range' 26583 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26583 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26583_6570
        (checked_append 6575 5 5 partners26583_6575 partners26583_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26583_6585 partners26583_6590)
        (checked_append 6595 7 10 partners26583_6595 partners26583_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26583_6612 partners26583_6622)
        (checked_append 6632 10 10 partners26583_6632 partners26583_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26583_6652 partners26583_6662)
        (checked_append 6672 10 7 partners26583_6672 partners26583_6682)))))

theorem coverRun26583 : (List.range' 26583 1).all checkCoverage=true :=
  cornerCoverage26583
set_option maxRecDepth 20000 in
theorem coverRun26584 : (List.range' 26584 2).all checkCoverage=true := indexed_coverage_range 26584 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26586_6570 : (List.range' 6570 5).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6575 : (List.range' 6575 5).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6580 : (List.range' 6580 5).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6585 : (List.range' 6585 5).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6590 : (List.range' 6590 5).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6595 : (List.range' 6595 7).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6602 : (List.range' 6602 10).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6612 : (List.range' 6612 10).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6622 : (List.range' 6622 10).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6632 : (List.range' 6632 10).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6642 : (List.range' 6642 10).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6652 : (List.range' 6652 10).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6662 : (List.range' 6662 10).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6672 : (List.range' 6672 10).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26586_6682 : (List.range' 6682 7).all (neighborCheck 26586)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26586 : (List.range' 26586 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26586 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26586_6570
        (checked_append 6575 5 5 partners26586_6575 partners26586_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26586_6585 partners26586_6590)
        (checked_append 6595 7 10 partners26586_6595 partners26586_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26586_6612 partners26586_6622)
        (checked_append 6632 10 10 partners26586_6632 partners26586_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26586_6652 partners26586_6662)
        (checked_append 6672 10 7 partners26586_6672 partners26586_6682)))))

theorem coverRun26586 : (List.range' 26586 1).all checkCoverage=true :=
  cornerCoverage26586
set_option maxRecDepth 20000 in
theorem coverRun26587 : (List.range' 26587 2).all checkCoverage=true := indexed_coverage_range 26587 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26589_6570 : (List.range' 6570 5).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6575 : (List.range' 6575 5).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6580 : (List.range' 6580 5).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6585 : (List.range' 6585 5).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6590 : (List.range' 6590 5).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6595 : (List.range' 6595 7).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6602 : (List.range' 6602 10).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6612 : (List.range' 6612 10).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6622 : (List.range' 6622 10).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6632 : (List.range' 6632 10).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6642 : (List.range' 6642 10).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6652 : (List.range' 6652 10).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6662 : (List.range' 6662 10).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6672 : (List.range' 6672 10).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26589_6682 : (List.range' 6682 7).all (neighborCheck 26589)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26589 : (List.range' 26589 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26589 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26589_6570
        (checked_append 6575 5 5 partners26589_6575 partners26589_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26589_6585 partners26589_6590)
        (checked_append 6595 7 10 partners26589_6595 partners26589_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26589_6612 partners26589_6622)
        (checked_append 6632 10 10 partners26589_6632 partners26589_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26589_6652 partners26589_6662)
        (checked_append 6672 10 7 partners26589_6672 partners26589_6682)))))

theorem coverRun26589 : (List.range' 26589 1).all checkCoverage=true :=
  cornerCoverage26589
set_option maxRecDepth 20000 in
theorem coverRun26590 : (List.range' 26590 2).all checkCoverage=true := indexed_coverage_range 26590 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26592_6570 : (List.range' 6570 5).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6575 : (List.range' 6575 5).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6580 : (List.range' 6580 5).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6585 : (List.range' 6585 5).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6590 : (List.range' 6590 5).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6595 : (List.range' 6595 7).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6602 : (List.range' 6602 10).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6612 : (List.range' 6612 10).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6622 : (List.range' 6622 10).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6632 : (List.range' 6632 10).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6642 : (List.range' 6642 10).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6652 : (List.range' 6652 10).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6662 : (List.range' 6662 10).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6672 : (List.range' 6672 10).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26592_6682 : (List.range' 6682 7).all (neighborCheck 26592)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26592 : (List.range' 26592 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26592 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26592_6570
        (checked_append 6575 5 5 partners26592_6575 partners26592_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26592_6585 partners26592_6590)
        (checked_append 6595 7 10 partners26592_6595 partners26592_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26592_6612 partners26592_6622)
        (checked_append 6632 10 10 partners26592_6632 partners26592_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26592_6652 partners26592_6662)
        (checked_append 6672 10 7 partners26592_6672 partners26592_6682)))))

theorem coverRun26592 : (List.range' 26592 1).all checkCoverage=true :=
  cornerCoverage26592
set_option maxRecDepth 20000 in
theorem coverRun26593 : (List.range' 26593 2).all checkCoverage=true := indexed_coverage_range 26593 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar49_2 (a : Nat) (lo : 26583≤a) (hi : a<26595) : checkCoverage a=true := by
  by_cases s26589 : a<26589
  ·
    by_cases s26586 : a<26586
    ·
      by_cases s26584 : a<26584
      ·
        exact List.all_eq_true.mp coverRun26583 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26584 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26587 : a<26587
      ·
        exact List.all_eq_true.mp coverRun26586 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26587 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26592 : a<26592
    ·
      by_cases s26590 : a<26590
      ·
        exact List.all_eq_true.mp coverRun26589 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26590 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26593 : a<26593
      ·
        exact List.all_eq_true.mp coverRun26592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26593 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
