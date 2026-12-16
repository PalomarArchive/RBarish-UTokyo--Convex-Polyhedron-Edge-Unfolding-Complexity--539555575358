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
theorem coverRun7020 : (List.range' 7020 16).all checkCoverage=true := indexed_coverage_range 7020 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7036 : (List.range' 7036 16).all checkCoverage=true := indexed_coverage_range 7036 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7052 : (List.range' 7052 16).all checkCoverage=true := indexed_coverage_range 7052 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7068 : (List.range' 7068 10).all checkCoverage=true := indexed_coverage_range 7068 10 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7078_12714 : (List.range' 12714 5).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12719 : (List.range' 12719 5).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12724 : (List.range' 12724 5).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12729 : (List.range' 12729 5).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12734 : (List.range' 12734 5).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12739 : (List.range' 12739 5).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12744 : (List.range' 12744 5).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12749 : (List.range' 12749 10).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12759 : (List.range' 12759 10).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12769 : (List.range' 12769 10).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12779 : (List.range' 12779 10).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12789 : (List.range' 12789 10).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12799 : (List.range' 12799 10).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12809 : (List.range' 12809 10).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7078_12819 : (List.range' 12819 8).all (neighborCheck 7078)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7078 : (List.range' 7078 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7078 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7078_12714
        (checked_append 12719 5 5 partners7078_12719 partners7078_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7078_12729 partners7078_12734)
        (checked_append 12739 5 5 partners7078_12739 partners7078_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7078_12749 partners7078_12759)
        (checked_append 12769 10 10 partners7078_12769 partners7078_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7078_12789 partners7078_12799)
        (checked_append 12809 10 8 partners7078_12809 partners7078_12819)))))

theorem coverRun7078 : (List.range' 7078 1).all checkCoverage=true :=
  cornerCoverage7078
set_option maxRecDepth 20000 in
theorem coverRun7079 : (List.range' 7079 16).all checkCoverage=true := indexed_coverage_range 7079 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7095 : (List.range' 7095 6).all checkCoverage=true := indexed_coverage_range 7095 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7101_12714 : (List.range' 12714 5).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12719 : (List.range' 12719 5).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12724 : (List.range' 12724 5).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12729 : (List.range' 12729 5).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12734 : (List.range' 12734 5).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12739 : (List.range' 12739 5).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12744 : (List.range' 12744 5).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12749 : (List.range' 12749 10).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12759 : (List.range' 12759 10).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12769 : (List.range' 12769 10).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12779 : (List.range' 12779 10).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12789 : (List.range' 12789 10).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12799 : (List.range' 12799 10).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12809 : (List.range' 12809 10).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7101_12819 : (List.range' 12819 8).all (neighborCheck 7101)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7101 : (List.range' 7101 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7101 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7101_12714
        (checked_append 12719 5 5 partners7101_12719 partners7101_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7101_12729 partners7101_12734)
        (checked_append 12739 5 5 partners7101_12739 partners7101_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7101_12749 partners7101_12759)
        (checked_append 12769 10 10 partners7101_12769 partners7101_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7101_12789 partners7101_12799)
        (checked_append 12809 10 8 partners7101_12809 partners7101_12819)))))

theorem coverRun7101 : (List.range' 7101 1).all checkCoverage=true :=
  cornerCoverage7101
set_option maxRecDepth 20000 in
theorem coverRun7102 : (List.range' 7102 2).all checkCoverage=true := indexed_coverage_range 7102 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7104_12714 : (List.range' 12714 5).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12719 : (List.range' 12719 5).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12724 : (List.range' 12724 5).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12729 : (List.range' 12729 5).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12734 : (List.range' 12734 5).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12739 : (List.range' 12739 5).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12744 : (List.range' 12744 5).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12749 : (List.range' 12749 10).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12759 : (List.range' 12759 10).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12769 : (List.range' 12769 10).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12779 : (List.range' 12779 10).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12789 : (List.range' 12789 10).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12799 : (List.range' 12799 10).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12809 : (List.range' 12809 10).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7104_12819 : (List.range' 12819 8).all (neighborCheck 7104)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7104 : (List.range' 7104 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7104 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7104_12714
        (checked_append 12719 5 5 partners7104_12719 partners7104_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7104_12729 partners7104_12734)
        (checked_append 12739 5 5 partners7104_12739 partners7104_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7104_12749 partners7104_12759)
        (checked_append 12769 10 10 partners7104_12769 partners7104_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7104_12789 partners7104_12799)
        (checked_append 12809 10 8 partners7104_12809 partners7104_12819)))))

theorem coverRun7104 : (List.range' 7104 1).all checkCoverage=true :=
  cornerCoverage7104
set_option maxRecDepth 20000 in
theorem coverRun7105 : (List.range' 7105 2).all checkCoverage=true := indexed_coverage_range 7105 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7107_12714 : (List.range' 12714 5).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12719 : (List.range' 12719 5).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12724 : (List.range' 12724 5).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12729 : (List.range' 12729 5).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12734 : (List.range' 12734 5).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12739 : (List.range' 12739 5).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12744 : (List.range' 12744 5).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12749 : (List.range' 12749 10).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12759 : (List.range' 12759 10).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12769 : (List.range' 12769 10).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12779 : (List.range' 12779 10).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12789 : (List.range' 12789 10).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12799 : (List.range' 12799 10).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12809 : (List.range' 12809 10).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7107_12819 : (List.range' 12819 8).all (neighborCheck 7107)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7107 : (List.range' 7107 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7107 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7107_12714
        (checked_append 12719 5 5 partners7107_12719 partners7107_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7107_12729 partners7107_12734)
        (checked_append 12739 5 5 partners7107_12739 partners7107_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7107_12749 partners7107_12759)
        (checked_append 12769 10 10 partners7107_12769 partners7107_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7107_12789 partners7107_12799)
        (checked_append 12809 10 8 partners7107_12809 partners7107_12819)))))

theorem coverRun7107 : (List.range' 7107 1).all checkCoverage=true :=
  cornerCoverage7107
set_option maxRecDepth 20000 in
theorem coverRun7108 : (List.range' 7108 2).all checkCoverage=true := indexed_coverage_range 7108 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar13_0 (a : Nat) (lo : 7020≤a) (hi : a<7110) : checkCoverage a=true := by
  by_cases s7095 : a<7095
  ·
    by_cases s7068 : a<7068
    ·
      by_cases s7036 : a<7036
      ·
        exact List.all_eq_true.mp coverRun7020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7052 : a<7052
        ·
          exact List.all_eq_true.mp coverRun7036 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7078 : a<7078
      ·
        exact List.all_eq_true.mp coverRun7068 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7079 : a<7079
        ·
          exact List.all_eq_true.mp coverRun7078 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7079 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7104 : a<7104
    ·
      by_cases s7101 : a<7101
      ·
        exact List.all_eq_true.mp coverRun7095 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7102 : a<7102
        ·
          exact List.all_eq_true.mp coverRun7101 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7102 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7107 : a<7107
      ·
        by_cases s7105 : a<7105
        ·
          exact List.all_eq_true.mp coverRun7104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7105 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7108 : a<7108
        ·
          exact List.all_eq_true.mp coverRun7107 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7108 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
