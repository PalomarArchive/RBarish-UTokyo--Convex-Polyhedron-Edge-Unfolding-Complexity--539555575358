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
theorem coverRun25584 : (List.range' 25584 16).all checkCoverage=true := indexed_coverage_range 25584 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25600 : (List.range' 25600 16).all checkCoverage=true := indexed_coverage_range 25600 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25616 : (List.range' 25616 16).all checkCoverage=true := indexed_coverage_range 25616 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25632 : (List.range' 25632 16).all checkCoverage=true := indexed_coverage_range 25632 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25648 : (List.range' 25648 16).all checkCoverage=true := indexed_coverage_range 25648 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25664 : (List.range' 25664 16).all checkCoverage=true := indexed_coverage_range 25664 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25680 : (List.range' 25680 16).all checkCoverage=true := indexed_coverage_range 25680 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25696 : (List.range' 25696 16).all checkCoverage=true := indexed_coverage_range 25696 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25712 : (List.range' 25712 11).all checkCoverage=true := indexed_coverage_range 25712 11 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25723_12649 : (List.range' 12649 7).all (neighborCheck 25723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25723_12656 : (List.range' 12656 10).all (neighborCheck 25723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25723_12666 : (List.range' 12666 10).all (neighborCheck 25723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25723_12676 : (List.range' 12676 10).all (neighborCheck 25723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25723_12686 : (List.range' 12686 10).all (neighborCheck 25723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25723_12696 : (List.range' 12696 10).all (neighborCheck 25723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25723_12706 : (List.range' 12706 8).all (neighborCheck 25723)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25723 : (List.range' 25723 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25723 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25723_12649
      (checked_append 12656 10 10 partners25723_12656 partners25723_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25723_12676 partners25723_12686)
      (checked_append 12696 10 8 partners25723_12696 partners25723_12706))))

theorem coverRun25723 : (List.range' 25723 1).all checkCoverage=true :=
  cornerCoverage25723
set_option maxRecDepth 20000 in
theorem coverRun25724 : (List.range' 25724 16).all checkCoverage=true := indexed_coverage_range 25724 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25740 : (List.range' 25740 5).all checkCoverage=true := indexed_coverage_range 25740 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25745_12649 : (List.range' 12649 7).all (neighborCheck 25745)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25745_12656 : (List.range' 12656 10).all (neighborCheck 25745)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25745_12666 : (List.range' 12666 10).all (neighborCheck 25745)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25745_12676 : (List.range' 12676 10).all (neighborCheck 25745)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25745_12686 : (List.range' 12686 10).all (neighborCheck 25745)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25745_12696 : (List.range' 12696 10).all (neighborCheck 25745)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25745_12706 : (List.range' 12706 8).all (neighborCheck 25745)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25745 : (List.range' 25745 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25745 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25745_12649
      (checked_append 12656 10 10 partners25745_12656 partners25745_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25745_12676 partners25745_12686)
      (checked_append 12696 10 8 partners25745_12696 partners25745_12706))))

theorem coverRun25745 : (List.range' 25745 1).all checkCoverage=true :=
  cornerCoverage25745
set_option maxRecDepth 20000 in
theorem coverRun25746 : (List.range' 25746 16).all checkCoverage=true := indexed_coverage_range 25746 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25762 : (List.range' 25762 2).all checkCoverage=true := indexed_coverage_range 25762 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar47_3 (a : Nat) (lo : 25584≤a) (hi : a<25764) : checkCoverage a=true := by
  by_cases s25696 : a<25696
  ·
    by_cases s25632 : a<25632
    ·
      by_cases s25600 : a<25600
      ·
        exact List.all_eq_true.mp coverRun25584 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25616 : a<25616
        ·
          exact List.all_eq_true.mp coverRun25600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25616 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25664 : a<25664
      ·
        by_cases s25648 : a<25648
        ·
          exact List.all_eq_true.mp coverRun25632 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25680 : a<25680
        ·
          exact List.all_eq_true.mp coverRun25664 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25740 : a<25740
    ·
      by_cases s25723 : a<25723
      ·
        by_cases s25712 : a<25712
        ·
          exact List.all_eq_true.mp coverRun25696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25724 : a<25724
        ·
          exact List.all_eq_true.mp coverRun25723 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25724 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25746 : a<25746
      ·
        by_cases s25745 : a<25745
        ·
          exact List.all_eq_true.mp coverRun25740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25745 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25762 : a<25762
        ·
          exact List.all_eq_true.mp coverRun25746 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25762 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
