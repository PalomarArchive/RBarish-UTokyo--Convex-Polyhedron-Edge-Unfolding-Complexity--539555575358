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
private theorem partners30792_6570 : (List.range' 6570 5).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6575 : (List.range' 6575 5).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6580 : (List.range' 6580 5).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6585 : (List.range' 6585 5).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6590 : (List.range' 6590 5).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6595 : (List.range' 6595 6).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6601 : (List.range' 6601 10).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6611 : (List.range' 6611 10).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6621 : (List.range' 6621 10).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6631 : (List.range' 6631 10).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6641 : (List.range' 6641 10).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6651 : (List.range' 6651 10).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6661 : (List.range' 6661 10).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6671 : (List.range' 6671 10).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30792_6681 : (List.range' 6681 8).all (neighborCheck 30792)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30792 : (List.range' 30792 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30792 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30792_6570
        (checked_append 6575 5 5 partners30792_6575 partners30792_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30792_6585 partners30792_6590)
        (checked_append 6595 6 10 partners30792_6595 partners30792_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30792_6611 partners30792_6621)
        (checked_append 6631 10 10 partners30792_6631 partners30792_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30792_6651 partners30792_6661)
        (checked_append 6671 10 8 partners30792_6671 partners30792_6681)))))

theorem coverRun30792 : (List.range' 30792 1).all checkCoverage=true :=
  cornerCoverage30792
set_option maxRecDepth 20000 in
theorem coverRun30793 : (List.range' 30793 2).all checkCoverage=true := indexed_coverage_range 30793 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30795_6570 : (List.range' 6570 5).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6575 : (List.range' 6575 5).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6580 : (List.range' 6580 5).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6585 : (List.range' 6585 5).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6590 : (List.range' 6590 5).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6595 : (List.range' 6595 6).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6601 : (List.range' 6601 10).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6611 : (List.range' 6611 10).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6621 : (List.range' 6621 10).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6631 : (List.range' 6631 10).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6641 : (List.range' 6641 10).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6651 : (List.range' 6651 10).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6661 : (List.range' 6661 10).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6671 : (List.range' 6671 10).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30795_6681 : (List.range' 6681 8).all (neighborCheck 30795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30795 : (List.range' 30795 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30795 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30795_6570
        (checked_append 6575 5 5 partners30795_6575 partners30795_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30795_6585 partners30795_6590)
        (checked_append 6595 6 10 partners30795_6595 partners30795_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30795_6611 partners30795_6621)
        (checked_append 6631 10 10 partners30795_6631 partners30795_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30795_6651 partners30795_6661)
        (checked_append 6671 10 8 partners30795_6671 partners30795_6681)))))

theorem coverRun30795 : (List.range' 30795 1).all checkCoverage=true :=
  cornerCoverage30795
set_option maxRecDepth 20000 in
theorem coverRun30796 : (List.range' 30796 2).all checkCoverage=true := indexed_coverage_range 30796 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30798_6570 : (List.range' 6570 5).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6575 : (List.range' 6575 5).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6580 : (List.range' 6580 5).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6585 : (List.range' 6585 5).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6590 : (List.range' 6590 5).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6595 : (List.range' 6595 6).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6601 : (List.range' 6601 10).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6611 : (List.range' 6611 10).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6621 : (List.range' 6621 10).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6631 : (List.range' 6631 10).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6641 : (List.range' 6641 10).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6651 : (List.range' 6651 10).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6661 : (List.range' 6661 10).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6671 : (List.range' 6671 10).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30798_6681 : (List.range' 6681 8).all (neighborCheck 30798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30798 : (List.range' 30798 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30798 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30798_6570
        (checked_append 6575 5 5 partners30798_6575 partners30798_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30798_6585 partners30798_6590)
        (checked_append 6595 6 10 partners30798_6595 partners30798_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30798_6611 partners30798_6621)
        (checked_append 6631 10 10 partners30798_6631 partners30798_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30798_6651 partners30798_6661)
        (checked_append 6671 10 8 partners30798_6671 partners30798_6681)))))

theorem coverRun30798 : (List.range' 30798 1).all checkCoverage=true :=
  cornerCoverage30798
set_option maxRecDepth 20000 in
theorem coverRun30799 : (List.range' 30799 2).all checkCoverage=true := indexed_coverage_range 30799 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30801_6570 : (List.range' 6570 5).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6575 : (List.range' 6575 5).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6580 : (List.range' 6580 5).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6585 : (List.range' 6585 5).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6590 : (List.range' 6590 5).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6595 : (List.range' 6595 6).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6601 : (List.range' 6601 10).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6611 : (List.range' 6611 10).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6621 : (List.range' 6621 10).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6631 : (List.range' 6631 10).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6641 : (List.range' 6641 10).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6651 : (List.range' 6651 10).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6661 : (List.range' 6661 10).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6671 : (List.range' 6671 10).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30801_6681 : (List.range' 6681 8).all (neighborCheck 30801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30801 : (List.range' 30801 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30801 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30801_6570
        (checked_append 6575 5 5 partners30801_6575 partners30801_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30801_6585 partners30801_6590)
        (checked_append 6595 6 10 partners30801_6595 partners30801_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30801_6611 partners30801_6621)
        (checked_append 6631 10 10 partners30801_6631 partners30801_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30801_6651 partners30801_6661)
        (checked_append 6671 10 8 partners30801_6671 partners30801_6681)))))

theorem coverRun30801 : (List.range' 30801 1).all checkCoverage=true :=
  cornerCoverage30801
set_option maxRecDepth 20000 in
theorem coverRun30802 : (List.range' 30802 2).all checkCoverage=true := indexed_coverage_range 30802 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar57_1 (a : Nat) (lo : 30792≤a) (hi : a<30804) : checkCoverage a=true := by
  by_cases s30798 : a<30798
  ·
    by_cases s30795 : a<30795
    ·
      by_cases s30793 : a<30793
      ·
        exact List.all_eq_true.mp coverRun30792 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30793 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30796 : a<30796
      ·
        exact List.all_eq_true.mp coverRun30795 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30796 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30801 : a<30801
    ·
      by_cases s30799 : a<30799
      ·
        exact List.all_eq_true.mp coverRun30798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30799 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30802 : a<30802
      ·
        exact List.all_eq_true.mp coverRun30801 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
