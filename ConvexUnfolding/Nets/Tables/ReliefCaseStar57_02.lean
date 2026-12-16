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
private theorem partners30804_6570 : (List.range' 6570 5).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6575 : (List.range' 6575 5).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6580 : (List.range' 6580 5).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6585 : (List.range' 6585 5).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6590 : (List.range' 6590 5).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6595 : (List.range' 6595 6).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6601 : (List.range' 6601 10).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6611 : (List.range' 6611 10).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6621 : (List.range' 6621 10).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6631 : (List.range' 6631 10).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6641 : (List.range' 6641 10).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6651 : (List.range' 6651 10).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6661 : (List.range' 6661 10).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6671 : (List.range' 6671 10).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners30804_6681 : (List.range' 6681 8).all (neighborCheck 30804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage30804 : (List.range' 30804 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 30804 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners30804_6570
        (checked_append 6575 5 5 partners30804_6575 partners30804_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners30804_6585 partners30804_6590)
        (checked_append 6595 6 10 partners30804_6595 partners30804_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners30804_6611 partners30804_6621)
        (checked_append 6631 10 10 partners30804_6631 partners30804_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners30804_6651 partners30804_6661)
        (checked_append 6671 10 8 partners30804_6671 partners30804_6681)))))

theorem coverRun30804 : (List.range' 30804 1).all checkCoverage=true :=
  cornerCoverage30804
set_option maxRecDepth 20000 in
theorem coverRun30805 : (List.range' 30805 16).all checkCoverage=true := indexed_coverage_range 30805 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30821 : (List.range' 30821 16).all checkCoverage=true := indexed_coverage_range 30821 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30837 : (List.range' 30837 16).all checkCoverage=true := indexed_coverage_range 30837 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30853 : (List.range' 30853 16).all checkCoverage=true := indexed_coverage_range 30853 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30869 : (List.range' 30869 16).all checkCoverage=true := indexed_coverage_range 30869 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30885 : (List.range' 30885 16).all checkCoverage=true := indexed_coverage_range 30885 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30901 : (List.range' 30901 16).all checkCoverage=true := indexed_coverage_range 30901 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30917 : (List.range' 30917 16).all checkCoverage=true := indexed_coverage_range 30917 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30933 : (List.range' 30933 16).all checkCoverage=true := indexed_coverage_range 30933 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30949 : (List.range' 30949 16).all checkCoverage=true := indexed_coverage_range 30949 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30965 : (List.range' 30965 16).all checkCoverage=true := indexed_coverage_range 30965 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30981 : (List.range' 30981 3).all checkCoverage=true := indexed_coverage_range 30981 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar57_2 (a : Nat) (lo : 30804≤a) (hi : a<30984) : checkCoverage a=true := by
  by_cases s30885 : a<30885
  ·
    by_cases s30837 : a<30837
    ·
      by_cases s30805 : a<30805
      ·
        exact List.all_eq_true.mp coverRun30804 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30821 : a<30821
        ·
          exact List.all_eq_true.mp coverRun30805 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30821 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30853 : a<30853
      ·
        exact List.all_eq_true.mp coverRun30837 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30869 : a<30869
        ·
          exact List.all_eq_true.mp coverRun30853 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30869 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30933 : a<30933
    ·
      by_cases s30901 : a<30901
      ·
        exact List.all_eq_true.mp coverRun30885 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30917 : a<30917
        ·
          exact List.all_eq_true.mp coverRun30901 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30917 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30965 : a<30965
      ·
        by_cases s30949 : a<30949
        ·
          exact List.all_eq_true.mp coverRun30933 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30949 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30981 : a<30981
        ·
          exact List.all_eq_true.mp coverRun30965 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30981 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
