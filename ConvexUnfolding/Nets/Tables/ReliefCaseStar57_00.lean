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
private theorem partners30780_6570 : (List.range' 6570 5).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6575 : (List.range' 6575 5).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6580 : (List.range' 6580 5).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6585 : (List.range' 6585 5).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6590 : (List.range' 6590 5).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6595 : (List.range' 6595 6).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6601 : (List.range' 6601 10).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6611 : (List.range' 6611 10).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6621 : (List.range' 6621 10).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6631 : (List.range' 6631 10).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6641 : (List.range' 6641 10).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6651 : (List.range' 6651 10).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6661 : (List.range' 6661 10).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6671 : (List.range' 6671 10).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30780_6681 : (List.range' 6681 8).all (neighborCheck 30780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30780 : (List.range' 30780 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30780 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30780_6570
        (checked_append 6575 5 5 partners30780_6575 partners30780_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30780_6585 partners30780_6590)
        (checked_append 6595 6 10 partners30780_6595 partners30780_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30780_6611 partners30780_6621)
        (checked_append 6631 10 10 partners30780_6631 partners30780_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30780_6651 partners30780_6661)
        (checked_append 6671 10 8 partners30780_6671 partners30780_6681)))))

theorem coverRun30780 : (List.range' 30780 1).all checkCoverage=true :=
  cornerCoverage30780
set_option maxRecDepth 20000 in
theorem coverRun30781 : (List.range' 30781 2).all checkCoverage=true := indexed_coverage_range 30781 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30783_6570 : (List.range' 6570 5).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6575 : (List.range' 6575 5).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6580 : (List.range' 6580 5).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6585 : (List.range' 6585 5).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6590 : (List.range' 6590 5).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6595 : (List.range' 6595 6).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6601 : (List.range' 6601 10).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6611 : (List.range' 6611 10).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6621 : (List.range' 6621 10).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6631 : (List.range' 6631 10).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6641 : (List.range' 6641 10).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6651 : (List.range' 6651 10).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6661 : (List.range' 6661 10).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6671 : (List.range' 6671 10).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30783_6681 : (List.range' 6681 8).all (neighborCheck 30783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30783 : (List.range' 30783 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30783 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30783_6570
        (checked_append 6575 5 5 partners30783_6575 partners30783_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30783_6585 partners30783_6590)
        (checked_append 6595 6 10 partners30783_6595 partners30783_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30783_6611 partners30783_6621)
        (checked_append 6631 10 10 partners30783_6631 partners30783_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30783_6651 partners30783_6661)
        (checked_append 6671 10 8 partners30783_6671 partners30783_6681)))))

theorem coverRun30783 : (List.range' 30783 1).all checkCoverage=true :=
  cornerCoverage30783
set_option maxRecDepth 20000 in
theorem coverRun30784 : (List.range' 30784 2).all checkCoverage=true := indexed_coverage_range 30784 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30786_6570 : (List.range' 6570 5).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6575 : (List.range' 6575 5).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6580 : (List.range' 6580 5).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6585 : (List.range' 6585 5).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6590 : (List.range' 6590 5).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6595 : (List.range' 6595 6).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6601 : (List.range' 6601 10).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6611 : (List.range' 6611 10).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6621 : (List.range' 6621 10).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6631 : (List.range' 6631 10).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6641 : (List.range' 6641 10).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6651 : (List.range' 6651 10).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6661 : (List.range' 6661 10).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6671 : (List.range' 6671 10).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30786_6681 : (List.range' 6681 8).all (neighborCheck 30786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30786 : (List.range' 30786 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30786 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30786_6570
        (checked_append 6575 5 5 partners30786_6575 partners30786_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30786_6585 partners30786_6590)
        (checked_append 6595 6 10 partners30786_6595 partners30786_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30786_6611 partners30786_6621)
        (checked_append 6631 10 10 partners30786_6631 partners30786_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30786_6651 partners30786_6661)
        (checked_append 6671 10 8 partners30786_6671 partners30786_6681)))))

theorem coverRun30786 : (List.range' 30786 1).all checkCoverage=true :=
  cornerCoverage30786
set_option maxRecDepth 20000 in
theorem coverRun30787 : (List.range' 30787 2).all checkCoverage=true := indexed_coverage_range 30787 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30789_6570 : (List.range' 6570 5).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6575 : (List.range' 6575 5).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6580 : (List.range' 6580 5).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6585 : (List.range' 6585 5).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6590 : (List.range' 6590 5).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6595 : (List.range' 6595 6).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6601 : (List.range' 6601 10).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6611 : (List.range' 6611 10).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6621 : (List.range' 6621 10).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6631 : (List.range' 6631 10).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6641 : (List.range' 6641 10).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6651 : (List.range' 6651 10).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6661 : (List.range' 6661 10).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6671 : (List.range' 6671 10).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30789_6681 : (List.range' 6681 8).all (neighborCheck 30789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30789 : (List.range' 30789 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30789 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30789_6570
        (checked_append 6575 5 5 partners30789_6575 partners30789_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30789_6585 partners30789_6590)
        (checked_append 6595 6 10 partners30789_6595 partners30789_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30789_6611 partners30789_6621)
        (checked_append 6631 10 10 partners30789_6631 partners30789_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30789_6651 partners30789_6661)
        (checked_append 6671 10 8 partners30789_6671 partners30789_6681)))))

theorem coverRun30789 : (List.range' 30789 1).all checkCoverage=true :=
  cornerCoverage30789
set_option maxRecDepth 20000 in
theorem coverRun30790 : (List.range' 30790 2).all checkCoverage=true := indexed_coverage_range 30790 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar57_0 (a : Nat) (lo : 30780≤a) (hi : a<30792) : checkCoverage a=true := by
  by_cases s30786 : a<30786
  ·
    by_cases s30783 : a<30783
    ·
      by_cases s30781 : a<30781
      ·
        exact List.all_eq_true.mp coverRun30780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30781 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30784 : a<30784
      ·
        exact List.all_eq_true.mp coverRun30783 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30784 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30789 : a<30789
    ·
      by_cases s30787 : a<30787
      ·
        exact List.all_eq_true.mp coverRun30786 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30787 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30790 : a<30790
      ·
        exact List.all_eq_true.mp coverRun30789 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30790 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
