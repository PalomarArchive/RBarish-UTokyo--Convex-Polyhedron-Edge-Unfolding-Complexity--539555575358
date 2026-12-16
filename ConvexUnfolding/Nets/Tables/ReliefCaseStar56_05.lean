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
private theorem partners30768_6570 : (List.range' 6570 5).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6575 : (List.range' 6575 5).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6580 : (List.range' 6580 5).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6585 : (List.range' 6585 5).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6590 : (List.range' 6590 5).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6595 : (List.range' 6595 6).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6601 : (List.range' 6601 10).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6611 : (List.range' 6611 10).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6621 : (List.range' 6621 10).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6631 : (List.range' 6631 10).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6641 : (List.range' 6641 10).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6651 : (List.range' 6651 10).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6661 : (List.range' 6661 10).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6671 : (List.range' 6671 10).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30768_6681 : (List.range' 6681 8).all (neighborCheck 30768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30768 : (List.range' 30768 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30768 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30768_6570
        (checked_append 6575 5 5 partners30768_6575 partners30768_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30768_6585 partners30768_6590)
        (checked_append 6595 6 10 partners30768_6595 partners30768_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30768_6611 partners30768_6621)
        (checked_append 6631 10 10 partners30768_6631 partners30768_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30768_6651 partners30768_6661)
        (checked_append 6671 10 8 partners30768_6671 partners30768_6681)))))

theorem coverRun30768 : (List.range' 30768 1).all checkCoverage=true :=
  cornerCoverage30768
set_option maxRecDepth 20000 in
theorem coverRun30769 : (List.range' 30769 2).all checkCoverage=true := indexed_coverage_range 30769 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30771_6570 : (List.range' 6570 5).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6575 : (List.range' 6575 5).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6580 : (List.range' 6580 5).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6585 : (List.range' 6585 5).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6590 : (List.range' 6590 5).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6595 : (List.range' 6595 6).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6601 : (List.range' 6601 10).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6611 : (List.range' 6611 10).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6621 : (List.range' 6621 10).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6631 : (List.range' 6631 10).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6641 : (List.range' 6641 10).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6651 : (List.range' 6651 10).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6661 : (List.range' 6661 10).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6671 : (List.range' 6671 10).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30771_6681 : (List.range' 6681 8).all (neighborCheck 30771)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30771 : (List.range' 30771 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30771 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30771_6570
        (checked_append 6575 5 5 partners30771_6575 partners30771_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30771_6585 partners30771_6590)
        (checked_append 6595 6 10 partners30771_6595 partners30771_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30771_6611 partners30771_6621)
        (checked_append 6631 10 10 partners30771_6631 partners30771_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30771_6651 partners30771_6661)
        (checked_append 6671 10 8 partners30771_6671 partners30771_6681)))))

theorem coverRun30771 : (List.range' 30771 1).all checkCoverage=true :=
  cornerCoverage30771
set_option maxRecDepth 20000 in
theorem coverRun30772 : (List.range' 30772 2).all checkCoverage=true := indexed_coverage_range 30772 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30774_6570 : (List.range' 6570 5).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6575 : (List.range' 6575 5).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6580 : (List.range' 6580 5).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6585 : (List.range' 6585 5).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6590 : (List.range' 6590 5).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6595 : (List.range' 6595 6).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6601 : (List.range' 6601 10).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6611 : (List.range' 6611 10).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6621 : (List.range' 6621 10).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6631 : (List.range' 6631 10).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6641 : (List.range' 6641 10).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6651 : (List.range' 6651 10).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6661 : (List.range' 6661 10).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6671 : (List.range' 6671 10).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30774_6681 : (List.range' 6681 8).all (neighborCheck 30774)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30774 : (List.range' 30774 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30774 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30774_6570
        (checked_append 6575 5 5 partners30774_6575 partners30774_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30774_6585 partners30774_6590)
        (checked_append 6595 6 10 partners30774_6595 partners30774_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30774_6611 partners30774_6621)
        (checked_append 6631 10 10 partners30774_6631 partners30774_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30774_6651 partners30774_6661)
        (checked_append 6671 10 8 partners30774_6671 partners30774_6681)))))

theorem coverRun30774 : (List.range' 30774 1).all checkCoverage=true :=
  cornerCoverage30774
set_option maxRecDepth 20000 in
theorem coverRun30775 : (List.range' 30775 2).all checkCoverage=true := indexed_coverage_range 30775 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners30777_6570 : (List.range' 6570 5).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6575 : (List.range' 6575 5).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6580 : (List.range' 6580 5).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6585 : (List.range' 6585 5).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6590 : (List.range' 6590 5).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6595 : (List.range' 6595 6).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6601 : (List.range' 6601 10).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6611 : (List.range' 6611 10).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6621 : (List.range' 6621 10).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6631 : (List.range' 6631 10).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6641 : (List.range' 6641 10).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6651 : (List.range' 6651 10).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6661 : (List.range' 6661 10).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6671 : (List.range' 6671 10).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30777_6681 : (List.range' 6681 8).all (neighborCheck 30777)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30777 : (List.range' 30777 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30777 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30777_6570
        (checked_append 6575 5 5 partners30777_6575 partners30777_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30777_6585 partners30777_6590)
        (checked_append 6595 6 10 partners30777_6595 partners30777_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30777_6611 partners30777_6621)
        (checked_append 6631 10 10 partners30777_6631 partners30777_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30777_6651 partners30777_6661)
        (checked_append 6671 10 8 partners30777_6671 partners30777_6681)))))

theorem coverRun30777 : (List.range' 30777 1).all checkCoverage=true :=
  cornerCoverage30777
set_option maxRecDepth 20000 in
theorem coverRun30778 : (List.range' 30778 2).all checkCoverage=true := indexed_coverage_range 30778 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar56_5 (a : Nat) (lo : 30768≤a) (hi : a<30780) : checkCoverage a=true := by
  by_cases s30774 : a<30774
  ·
    by_cases s30771 : a<30771
    ·
      by_cases s30769 : a<30769
      ·
        exact List.all_eq_true.mp coverRun30768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30769 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30772 : a<30772
      ·
        exact List.all_eq_true.mp coverRun30771 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30772 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30777 : a<30777
    ·
      by_cases s30775 : a<30775
      ·
        exact List.all_eq_true.mp coverRun30774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30775 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30778 : a<30778
      ·
        exact List.all_eq_true.mp coverRun30777 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun30778 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
