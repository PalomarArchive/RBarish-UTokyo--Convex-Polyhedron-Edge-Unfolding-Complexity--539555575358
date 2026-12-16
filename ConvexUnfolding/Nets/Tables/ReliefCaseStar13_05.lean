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
private theorem partners7494_12714 : (List.range' 12714 5).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12719 : (List.range' 12719 5).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12724 : (List.range' 12724 5).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12729 : (List.range' 12729 5).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12734 : (List.range' 12734 5).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12739 : (List.range' 12739 5).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12744 : (List.range' 12744 5).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12749 : (List.range' 12749 10).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12759 : (List.range' 12759 10).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12769 : (List.range' 12769 10).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12779 : (List.range' 12779 10).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12789 : (List.range' 12789 10).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12799 : (List.range' 12799 10).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12809 : (List.range' 12809 10).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7494_12819 : (List.range' 12819 8).all (neighborCheck 7494)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7494 : (List.range' 7494 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7494 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7494_12714
        (checked_append 12719 5 5 partners7494_12719 partners7494_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7494_12729 partners7494_12734)
        (checked_append 12739 5 5 partners7494_12739 partners7494_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7494_12749 partners7494_12759)
        (checked_append 12769 10 10 partners7494_12769 partners7494_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7494_12789 partners7494_12799)
        (checked_append 12809 10 8 partners7494_12809 partners7494_12819)))))

theorem coverRun7494 : (List.range' 7494 1).all checkCoverage=true :=
  cornerCoverage7494
set_option maxRecDepth 20000 in
theorem coverRun7495 : (List.range' 7495 2).all checkCoverage=true := indexed_coverage_range 7495 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7497_12714 : (List.range' 12714 5).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12719 : (List.range' 12719 5).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12724 : (List.range' 12724 5).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12729 : (List.range' 12729 5).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12734 : (List.range' 12734 5).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12739 : (List.range' 12739 5).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12744 : (List.range' 12744 5).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12749 : (List.range' 12749 10).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12759 : (List.range' 12759 10).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12769 : (List.range' 12769 10).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12779 : (List.range' 12779 10).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12789 : (List.range' 12789 10).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12799 : (List.range' 12799 10).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12809 : (List.range' 12809 10).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7497_12819 : (List.range' 12819 8).all (neighborCheck 7497)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7497 : (List.range' 7497 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7497 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7497_12714
        (checked_append 12719 5 5 partners7497_12719 partners7497_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7497_12729 partners7497_12734)
        (checked_append 12739 5 5 partners7497_12739 partners7497_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7497_12749 partners7497_12759)
        (checked_append 12769 10 10 partners7497_12769 partners7497_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7497_12789 partners7497_12799)
        (checked_append 12809 10 8 partners7497_12809 partners7497_12819)))))

theorem coverRun7497 : (List.range' 7497 1).all checkCoverage=true :=
  cornerCoverage7497
set_option maxRecDepth 20000 in
theorem coverRun7498 : (List.range' 7498 2).all checkCoverage=true := indexed_coverage_range 7498 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7500_12714 : (List.range' 12714 5).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12719 : (List.range' 12719 5).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12724 : (List.range' 12724 5).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12729 : (List.range' 12729 5).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12734 : (List.range' 12734 5).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12739 : (List.range' 12739 5).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12744 : (List.range' 12744 5).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12749 : (List.range' 12749 10).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12759 : (List.range' 12759 10).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12769 : (List.range' 12769 10).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12779 : (List.range' 12779 10).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12789 : (List.range' 12789 10).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12799 : (List.range' 12799 10).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12809 : (List.range' 12809 10).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7500_12819 : (List.range' 12819 8).all (neighborCheck 7500)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7500 : (List.range' 7500 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7500 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7500_12714
        (checked_append 12719 5 5 partners7500_12719 partners7500_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7500_12729 partners7500_12734)
        (checked_append 12739 5 5 partners7500_12739 partners7500_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7500_12749 partners7500_12759)
        (checked_append 12769 10 10 partners7500_12769 partners7500_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7500_12789 partners7500_12799)
        (checked_append 12809 10 8 partners7500_12809 partners7500_12819)))))

theorem coverRun7500 : (List.range' 7500 1).all checkCoverage=true :=
  cornerCoverage7500
set_option maxRecDepth 20000 in
theorem coverRun7501 : (List.range' 7501 2).all checkCoverage=true := indexed_coverage_range 7501 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7503_12714 : (List.range' 12714 5).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12719 : (List.range' 12719 5).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12724 : (List.range' 12724 5).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12729 : (List.range' 12729 5).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12734 : (List.range' 12734 5).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12739 : (List.range' 12739 5).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12744 : (List.range' 12744 5).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12749 : (List.range' 12749 10).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12759 : (List.range' 12759 10).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12769 : (List.range' 12769 10).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12779 : (List.range' 12779 10).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12789 : (List.range' 12789 10).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12799 : (List.range' 12799 10).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12809 : (List.range' 12809 10).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7503_12819 : (List.range' 12819 8).all (neighborCheck 7503)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7503 : (List.range' 7503 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7503 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7503_12714
        (checked_append 12719 5 5 partners7503_12719 partners7503_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7503_12729 partners7503_12734)
        (checked_append 12739 5 5 partners7503_12739 partners7503_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7503_12749 partners7503_12759)
        (checked_append 12769 10 10 partners7503_12769 partners7503_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7503_12789 partners7503_12799)
        (checked_append 12809 10 8 partners7503_12809 partners7503_12819)))))

theorem coverRun7503 : (List.range' 7503 1).all checkCoverage=true :=
  cornerCoverage7503
set_option maxRecDepth 20000 in
theorem coverRun7504 : (List.range' 7504 2).all checkCoverage=true := indexed_coverage_range 7504 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar13_5 (a : Nat) (lo : 7494≤a) (hi : a<7506) : checkCoverage a=true := by
  by_cases s7500 : a<7500
  ·
    by_cases s7497 : a<7497
    ·
      by_cases s7495 : a<7495
      ·
        exact List.all_eq_true.mp coverRun7494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7495 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7498 : a<7498
      ·
        exact List.all_eq_true.mp coverRun7497 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7498 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7503 : a<7503
    ·
      by_cases s7501 : a<7501
      ·
        exact List.all_eq_true.mp coverRun7500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7501 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7504 : a<7504
      ·
        exact List.all_eq_true.mp coverRun7503 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
