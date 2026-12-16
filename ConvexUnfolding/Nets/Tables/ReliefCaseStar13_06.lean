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
private theorem partners7506_12714 : (List.range' 12714 5).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12719 : (List.range' 12719 5).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12724 : (List.range' 12724 5).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12729 : (List.range' 12729 5).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12734 : (List.range' 12734 5).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12739 : (List.range' 12739 5).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12744 : (List.range' 12744 5).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12749 : (List.range' 12749 10).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12759 : (List.range' 12759 10).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12769 : (List.range' 12769 10).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12779 : (List.range' 12779 10).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12789 : (List.range' 12789 10).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12799 : (List.range' 12799 10).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12809 : (List.range' 12809 10).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7506_12819 : (List.range' 12819 8).all (neighborCheck 7506)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7506 : (List.range' 7506 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7506 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7506_12714
        (checked_append 12719 5 5 partners7506_12719 partners7506_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7506_12729 partners7506_12734)
        (checked_append 12739 5 5 partners7506_12739 partners7506_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7506_12749 partners7506_12759)
        (checked_append 12769 10 10 partners7506_12769 partners7506_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7506_12789 partners7506_12799)
        (checked_append 12809 10 8 partners7506_12809 partners7506_12819)))))

theorem coverRun7506 : (List.range' 7506 1).all checkCoverage=true :=
  cornerCoverage7506
set_option maxRecDepth 20000 in
theorem coverRun7507 : (List.range' 7507 2).all checkCoverage=true := indexed_coverage_range 7507 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7509_12714 : (List.range' 12714 5).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12719 : (List.range' 12719 5).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12724 : (List.range' 12724 5).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12729 : (List.range' 12729 5).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12734 : (List.range' 12734 5).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12739 : (List.range' 12739 5).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12744 : (List.range' 12744 5).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12749 : (List.range' 12749 10).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12759 : (List.range' 12759 10).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12769 : (List.range' 12769 10).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12779 : (List.range' 12779 10).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12789 : (List.range' 12789 10).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12799 : (List.range' 12799 10).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12809 : (List.range' 12809 10).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7509_12819 : (List.range' 12819 8).all (neighborCheck 7509)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7509 : (List.range' 7509 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7509 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7509_12714
        (checked_append 12719 5 5 partners7509_12719 partners7509_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7509_12729 partners7509_12734)
        (checked_append 12739 5 5 partners7509_12739 partners7509_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7509_12749 partners7509_12759)
        (checked_append 12769 10 10 partners7509_12769 partners7509_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7509_12789 partners7509_12799)
        (checked_append 12809 10 8 partners7509_12809 partners7509_12819)))))

theorem coverRun7509 : (List.range' 7509 1).all checkCoverage=true :=
  cornerCoverage7509
set_option maxRecDepth 20000 in
theorem coverRun7510 : (List.range' 7510 2).all checkCoverage=true := indexed_coverage_range 7510 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7512_12714 : (List.range' 12714 5).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12719 : (List.range' 12719 5).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12724 : (List.range' 12724 5).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12729 : (List.range' 12729 5).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12734 : (List.range' 12734 5).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12739 : (List.range' 12739 5).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12744 : (List.range' 12744 5).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12749 : (List.range' 12749 10).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12759 : (List.range' 12759 10).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12769 : (List.range' 12769 10).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12779 : (List.range' 12779 10).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12789 : (List.range' 12789 10).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12799 : (List.range' 12799 10).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12809 : (List.range' 12809 10).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7512_12819 : (List.range' 12819 8).all (neighborCheck 7512)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7512 : (List.range' 7512 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7512 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7512_12714
        (checked_append 12719 5 5 partners7512_12719 partners7512_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7512_12729 partners7512_12734)
        (checked_append 12739 5 5 partners7512_12739 partners7512_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7512_12749 partners7512_12759)
        (checked_append 12769 10 10 partners7512_12769 partners7512_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7512_12789 partners7512_12799)
        (checked_append 12809 10 8 partners7512_12809 partners7512_12819)))))

theorem coverRun7512 : (List.range' 7512 1).all checkCoverage=true :=
  cornerCoverage7512
set_option maxRecDepth 20000 in
theorem coverRun7513 : (List.range' 7513 16).all checkCoverage=true := indexed_coverage_range 7513 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7529 : (List.range' 7529 16).all checkCoverage=true := indexed_coverage_range 7529 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7545 : (List.range' 7545 15).all checkCoverage=true := indexed_coverage_range 7545 15 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar13_6 (a : Nat) (lo : 7506≤a) (hi : a<7560) : checkCoverage a=true := by
  by_cases s7512 : a<7512
  ·
    by_cases s7509 : a<7509
    ·
      by_cases s7507 : a<7507
      ·
        exact List.all_eq_true.mp coverRun7506 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7507 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7510 : a<7510
      ·
        exact List.all_eq_true.mp coverRun7509 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7510 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7529 : a<7529
    ·
      by_cases s7513 : a<7513
      ·
        exact List.all_eq_true.mp coverRun7512 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7513 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7545 : a<7545
      ·
        exact List.all_eq_true.mp coverRun7529 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7545 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
