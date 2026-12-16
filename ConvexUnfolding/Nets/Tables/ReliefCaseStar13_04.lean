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
theorem coverRun7314 : (List.range' 7314 16).all checkCoverage=true := indexed_coverage_range 7314 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7330 : (List.range' 7330 16).all checkCoverage=true := indexed_coverage_range 7330 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7346 : (List.range' 7346 16).all checkCoverage=true := indexed_coverage_range 7346 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7362 : (List.range' 7362 16).all checkCoverage=true := indexed_coverage_range 7362 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7378 : (List.range' 7378 16).all checkCoverage=true := indexed_coverage_range 7378 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7394 : (List.range' 7394 16).all checkCoverage=true := indexed_coverage_range 7394 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7410 : (List.range' 7410 16).all checkCoverage=true := indexed_coverage_range 7410 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7426 : (List.range' 7426 16).all checkCoverage=true := indexed_coverage_range 7426 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7442 : (List.range' 7442 16).all checkCoverage=true := indexed_coverage_range 7442 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7458 : (List.range' 7458 16).all checkCoverage=true := indexed_coverage_range 7458 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7474 : (List.range' 7474 16).all checkCoverage=true := indexed_coverage_range 7474 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7490 : (List.range' 7490 1).all checkCoverage=true := indexed_coverage_range 7490 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7491_12714 : (List.range' 12714 5).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12719 : (List.range' 12719 5).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12724 : (List.range' 12724 5).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12729 : (List.range' 12729 5).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12734 : (List.range' 12734 5).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12739 : (List.range' 12739 5).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12744 : (List.range' 12744 5).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12749 : (List.range' 12749 10).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12759 : (List.range' 12759 10).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12769 : (List.range' 12769 10).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12779 : (List.range' 12779 10).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12789 : (List.range' 12789 10).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12799 : (List.range' 12799 10).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12809 : (List.range' 12809 10).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7491_12819 : (List.range' 12819 8).all (neighborCheck 7491)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7491 : (List.range' 7491 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7491 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7491_12714
        (checked_append 12719 5 5 partners7491_12719 partners7491_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7491_12729 partners7491_12734)
        (checked_append 12739 5 5 partners7491_12739 partners7491_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7491_12749 partners7491_12759)
        (checked_append 12769 10 10 partners7491_12769 partners7491_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7491_12789 partners7491_12799)
        (checked_append 12809 10 8 partners7491_12809 partners7491_12819)))))

theorem coverRun7491 : (List.range' 7491 1).all checkCoverage=true :=
  cornerCoverage7491
set_option maxRecDepth 20000 in
theorem coverRun7492 : (List.range' 7492 2).all checkCoverage=true := indexed_coverage_range 7492 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar13_4 (a : Nat) (lo : 7314≤a) (hi : a<7494) : checkCoverage a=true := by
  by_cases s7426 : a<7426
  ·
    by_cases s7362 : a<7362
    ·
      by_cases s7330 : a<7330
      ·
        exact List.all_eq_true.mp coverRun7314 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7346 : a<7346
        ·
          exact List.all_eq_true.mp coverRun7330 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7394 : a<7394
      ·
        by_cases s7378 : a<7378
        ·
          exact List.all_eq_true.mp coverRun7362 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7378 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7410 : a<7410
        ·
          exact List.all_eq_true.mp coverRun7394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7410 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7474 : a<7474
    ·
      by_cases s7442 : a<7442
      ·
        exact List.all_eq_true.mp coverRun7426 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7458 : a<7458
        ·
          exact List.all_eq_true.mp coverRun7442 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7458 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7491 : a<7491
      ·
        by_cases s7490 : a<7490
        ·
          exact List.all_eq_true.mp coverRun7474 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7490 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7492 : a<7492
        ·
          exact List.all_eq_true.mp coverRun7491 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7492 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
