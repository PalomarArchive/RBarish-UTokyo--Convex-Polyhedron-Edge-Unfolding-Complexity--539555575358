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
private theorem partners26595_6570 : (List.range' 6570 5).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6575 : (List.range' 6575 5).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6580 : (List.range' 6580 5).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6585 : (List.range' 6585 5).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6590 : (List.range' 6590 5).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6595 : (List.range' 6595 7).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6602 : (List.range' 6602 10).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6612 : (List.range' 6612 10).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6622 : (List.range' 6622 10).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6632 : (List.range' 6632 10).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6642 : (List.range' 6642 10).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6652 : (List.range' 6652 10).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6662 : (List.range' 6662 10).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6672 : (List.range' 6672 10).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26595_6682 : (List.range' 6682 7).all (neighborCheck 26595)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26595 : (List.range' 26595 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26595 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26595_6570
        (checked_append 6575 5 5 partners26595_6575 partners26595_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26595_6585 partners26595_6590)
        (checked_append 6595 7 10 partners26595_6595 partners26595_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26595_6612 partners26595_6622)
        (checked_append 6632 10 10 partners26595_6632 partners26595_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26595_6652 partners26595_6662)
        (checked_append 6672 10 7 partners26595_6672 partners26595_6682)))))

theorem coverRun26595 : (List.range' 26595 1).all checkCoverage=true :=
  cornerCoverage26595
set_option maxRecDepth 20000 in
theorem coverRun26596 : (List.range' 26596 2).all checkCoverage=true := indexed_coverage_range 26596 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26598_6570 : (List.range' 6570 5).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6575 : (List.range' 6575 5).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6580 : (List.range' 6580 5).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6585 : (List.range' 6585 5).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6590 : (List.range' 6590 5).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6595 : (List.range' 6595 7).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6602 : (List.range' 6602 10).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6612 : (List.range' 6612 10).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6622 : (List.range' 6622 10).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6632 : (List.range' 6632 10).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6642 : (List.range' 6642 10).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6652 : (List.range' 6652 10).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6662 : (List.range' 6662 10).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6672 : (List.range' 6672 10).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26598_6682 : (List.range' 6682 7).all (neighborCheck 26598)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26598 : (List.range' 26598 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26598 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26598_6570
        (checked_append 6575 5 5 partners26598_6575 partners26598_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26598_6585 partners26598_6590)
        (checked_append 6595 7 10 partners26598_6595 partners26598_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26598_6612 partners26598_6622)
        (checked_append 6632 10 10 partners26598_6632 partners26598_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26598_6652 partners26598_6662)
        (checked_append 6672 10 7 partners26598_6672 partners26598_6682)))))

theorem coverRun26598 : (List.range' 26598 1).all checkCoverage=true :=
  cornerCoverage26598
set_option maxRecDepth 20000 in
theorem coverRun26599 : (List.range' 26599 2).all checkCoverage=true := indexed_coverage_range 26599 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26601_6570 : (List.range' 6570 5).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6575 : (List.range' 6575 5).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6580 : (List.range' 6580 5).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6585 : (List.range' 6585 5).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6590 : (List.range' 6590 5).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6595 : (List.range' 6595 7).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6602 : (List.range' 6602 10).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6612 : (List.range' 6612 10).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6622 : (List.range' 6622 10).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6632 : (List.range' 6632 10).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6642 : (List.range' 6642 10).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6652 : (List.range' 6652 10).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6662 : (List.range' 6662 10).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6672 : (List.range' 6672 10).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26601_6682 : (List.range' 6682 7).all (neighborCheck 26601)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26601 : (List.range' 26601 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26601 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26601_6570
        (checked_append 6575 5 5 partners26601_6575 partners26601_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26601_6585 partners26601_6590)
        (checked_append 6595 7 10 partners26601_6595 partners26601_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26601_6612 partners26601_6622)
        (checked_append 6632 10 10 partners26601_6632 partners26601_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26601_6652 partners26601_6662)
        (checked_append 6672 10 7 partners26601_6672 partners26601_6682)))))

theorem coverRun26601 : (List.range' 26601 1).all checkCoverage=true :=
  cornerCoverage26601
set_option maxRecDepth 20000 in
theorem coverRun26602 : (List.range' 26602 2).all checkCoverage=true := indexed_coverage_range 26602 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26604_6570 : (List.range' 6570 5).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6575 : (List.range' 6575 5).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6580 : (List.range' 6580 5).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6585 : (List.range' 6585 5).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6590 : (List.range' 6590 5).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6595 : (List.range' 6595 7).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6602 : (List.range' 6602 10).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6612 : (List.range' 6612 10).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6622 : (List.range' 6622 10).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6632 : (List.range' 6632 10).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6642 : (List.range' 6642 10).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6652 : (List.range' 6652 10).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6662 : (List.range' 6662 10).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6672 : (List.range' 6672 10).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26604_6682 : (List.range' 6682 7).all (neighborCheck 26604)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26604 : (List.range' 26604 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26604 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26604_6570
        (checked_append 6575 5 5 partners26604_6575 partners26604_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26604_6585 partners26604_6590)
        (checked_append 6595 7 10 partners26604_6595 partners26604_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26604_6612 partners26604_6622)
        (checked_append 6632 10 10 partners26604_6632 partners26604_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26604_6652 partners26604_6662)
        (checked_append 6672 10 7 partners26604_6672 partners26604_6682)))))

theorem coverRun26604 : (List.range' 26604 1).all checkCoverage=true :=
  cornerCoverage26604
set_option maxRecDepth 20000 in
theorem coverRun26605 : (List.range' 26605 2).all checkCoverage=true := indexed_coverage_range 26605 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar49_3 (a : Nat) (lo : 26595≤a) (hi : a<26607) : checkCoverage a=true := by
  by_cases s26601 : a<26601
  ·
    by_cases s26598 : a<26598
    ·
      by_cases s26596 : a<26596
      ·
        exact List.all_eq_true.mp coverRun26595 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26599 : a<26599
      ·
        exact List.all_eq_true.mp coverRun26598 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26599 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26604 : a<26604
    ·
      by_cases s26602 : a<26602
      ·
        exact List.all_eq_true.mp coverRun26601 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26602 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26605 : a<26605
      ·
        exact List.all_eq_true.mp coverRun26604 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26605 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
