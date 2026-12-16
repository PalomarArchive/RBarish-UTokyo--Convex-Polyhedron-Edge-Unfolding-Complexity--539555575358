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
private theorem partners26571_6570 : (List.range' 6570 5).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6575 : (List.range' 6575 5).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6580 : (List.range' 6580 5).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6585 : (List.range' 6585 5).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6590 : (List.range' 6590 5).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6595 : (List.range' 6595 7).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6602 : (List.range' 6602 10).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6612 : (List.range' 6612 10).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6622 : (List.range' 6622 10).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6632 : (List.range' 6632 10).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6642 : (List.range' 6642 10).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6652 : (List.range' 6652 10).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6662 : (List.range' 6662 10).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6672 : (List.range' 6672 10).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26571_6682 : (List.range' 6682 7).all (neighborCheck 26571)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26571 : (List.range' 26571 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26571 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26571_6570
        (checked_append 6575 5 5 partners26571_6575 partners26571_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26571_6585 partners26571_6590)
        (checked_append 6595 7 10 partners26571_6595 partners26571_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26571_6612 partners26571_6622)
        (checked_append 6632 10 10 partners26571_6632 partners26571_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26571_6652 partners26571_6662)
        (checked_append 6672 10 7 partners26571_6672 partners26571_6682)))))

theorem coverRun26571 : (List.range' 26571 1).all checkCoverage=true :=
  cornerCoverage26571
set_option maxRecDepth 20000 in
theorem coverRun26572 : (List.range' 26572 2).all checkCoverage=true := indexed_coverage_range 26572 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26574_6570 : (List.range' 6570 5).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6575 : (List.range' 6575 5).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6580 : (List.range' 6580 5).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6585 : (List.range' 6585 5).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6590 : (List.range' 6590 5).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6595 : (List.range' 6595 7).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6602 : (List.range' 6602 10).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6612 : (List.range' 6612 10).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6622 : (List.range' 6622 10).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6632 : (List.range' 6632 10).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6642 : (List.range' 6642 10).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6652 : (List.range' 6652 10).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6662 : (List.range' 6662 10).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6672 : (List.range' 6672 10).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26574_6682 : (List.range' 6682 7).all (neighborCheck 26574)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26574 : (List.range' 26574 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26574 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26574_6570
        (checked_append 6575 5 5 partners26574_6575 partners26574_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26574_6585 partners26574_6590)
        (checked_append 6595 7 10 partners26574_6595 partners26574_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26574_6612 partners26574_6622)
        (checked_append 6632 10 10 partners26574_6632 partners26574_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26574_6652 partners26574_6662)
        (checked_append 6672 10 7 partners26574_6672 partners26574_6682)))))

theorem coverRun26574 : (List.range' 26574 1).all checkCoverage=true :=
  cornerCoverage26574
set_option maxRecDepth 20000 in
theorem coverRun26575 : (List.range' 26575 2).all checkCoverage=true := indexed_coverage_range 26575 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26577_6570 : (List.range' 6570 5).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6575 : (List.range' 6575 5).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6580 : (List.range' 6580 5).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6585 : (List.range' 6585 5).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6590 : (List.range' 6590 5).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6595 : (List.range' 6595 7).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6602 : (List.range' 6602 10).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6612 : (List.range' 6612 10).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6622 : (List.range' 6622 10).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6632 : (List.range' 6632 10).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6642 : (List.range' 6642 10).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6652 : (List.range' 6652 10).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6662 : (List.range' 6662 10).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6672 : (List.range' 6672 10).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26577_6682 : (List.range' 6682 7).all (neighborCheck 26577)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26577 : (List.range' 26577 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26577 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26577_6570
        (checked_append 6575 5 5 partners26577_6575 partners26577_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26577_6585 partners26577_6590)
        (checked_append 6595 7 10 partners26577_6595 partners26577_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26577_6612 partners26577_6622)
        (checked_append 6632 10 10 partners26577_6632 partners26577_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26577_6652 partners26577_6662)
        (checked_append 6672 10 7 partners26577_6672 partners26577_6682)))))

theorem coverRun26577 : (List.range' 26577 1).all checkCoverage=true :=
  cornerCoverage26577
set_option maxRecDepth 20000 in
theorem coverRun26578 : (List.range' 26578 2).all checkCoverage=true := indexed_coverage_range 26578 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26580_6570 : (List.range' 6570 5).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6575 : (List.range' 6575 5).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6580 : (List.range' 6580 5).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6585 : (List.range' 6585 5).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6590 : (List.range' 6590 5).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6595 : (List.range' 6595 7).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6602 : (List.range' 6602 10).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6612 : (List.range' 6612 10).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6622 : (List.range' 6622 10).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6632 : (List.range' 6632 10).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6642 : (List.range' 6642 10).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6652 : (List.range' 6652 10).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6662 : (List.range' 6662 10).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6672 : (List.range' 6672 10).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26580_6682 : (List.range' 6682 7).all (neighborCheck 26580)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26580 : (List.range' 26580 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26580 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26580_6570
        (checked_append 6575 5 5 partners26580_6575 partners26580_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26580_6585 partners26580_6590)
        (checked_append 6595 7 10 partners26580_6595 partners26580_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26580_6612 partners26580_6622)
        (checked_append 6632 10 10 partners26580_6632 partners26580_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26580_6652 partners26580_6662)
        (checked_append 6672 10 7 partners26580_6672 partners26580_6682)))))

theorem coverRun26580 : (List.range' 26580 1).all checkCoverage=true :=
  cornerCoverage26580
set_option maxRecDepth 20000 in
theorem coverRun26581 : (List.range' 26581 2).all checkCoverage=true := indexed_coverage_range 26581 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar49_1 (a : Nat) (lo : 26571≤a) (hi : a<26583) : checkCoverage a=true := by
  by_cases s26577 : a<26577
  ·
    by_cases s26574 : a<26574
    ·
      by_cases s26572 : a<26572
      ·
        exact List.all_eq_true.mp coverRun26571 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26572 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26575 : a<26575
      ·
        exact List.all_eq_true.mp coverRun26574 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26575 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26580 : a<26580
    ·
      by_cases s26578 : a<26578
      ·
        exact List.all_eq_true.mp coverRun26577 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26578 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26581 : a<26581
      ·
        exact List.all_eq_true.mp coverRun26580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26581 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
