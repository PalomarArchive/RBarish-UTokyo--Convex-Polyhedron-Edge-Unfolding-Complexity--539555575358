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
private theorem partners7110_12714 : (List.range' 12714 5).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12719 : (List.range' 12719 5).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12724 : (List.range' 12724 5).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12729 : (List.range' 12729 5).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12734 : (List.range' 12734 5).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12739 : (List.range' 12739 5).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12744 : (List.range' 12744 5).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12749 : (List.range' 12749 10).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12759 : (List.range' 12759 10).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12769 : (List.range' 12769 10).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12779 : (List.range' 12779 10).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12789 : (List.range' 12789 10).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12799 : (List.range' 12799 10).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12809 : (List.range' 12809 10).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7110_12819 : (List.range' 12819 8).all (neighborCheck 7110)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7110 : (List.range' 7110 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7110 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7110_12714
        (checked_append 12719 5 5 partners7110_12719 partners7110_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7110_12729 partners7110_12734)
        (checked_append 12739 5 5 partners7110_12739 partners7110_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7110_12749 partners7110_12759)
        (checked_append 12769 10 10 partners7110_12769 partners7110_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7110_12789 partners7110_12799)
        (checked_append 12809 10 8 partners7110_12809 partners7110_12819)))))

theorem coverRun7110 : (List.range' 7110 1).all checkCoverage=true :=
  cornerCoverage7110
set_option maxRecDepth 20000 in
theorem coverRun7111 : (List.range' 7111 2).all checkCoverage=true := indexed_coverage_range 7111 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7113_12714 : (List.range' 12714 5).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12719 : (List.range' 12719 5).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12724 : (List.range' 12724 5).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12729 : (List.range' 12729 5).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12734 : (List.range' 12734 5).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12739 : (List.range' 12739 5).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12744 : (List.range' 12744 5).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12749 : (List.range' 12749 10).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12759 : (List.range' 12759 10).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12769 : (List.range' 12769 10).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12779 : (List.range' 12779 10).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12789 : (List.range' 12789 10).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12799 : (List.range' 12799 10).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12809 : (List.range' 12809 10).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7113_12819 : (List.range' 12819 8).all (neighborCheck 7113)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7113 : (List.range' 7113 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7113 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7113_12714
        (checked_append 12719 5 5 partners7113_12719 partners7113_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7113_12729 partners7113_12734)
        (checked_append 12739 5 5 partners7113_12739 partners7113_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7113_12749 partners7113_12759)
        (checked_append 12769 10 10 partners7113_12769 partners7113_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7113_12789 partners7113_12799)
        (checked_append 12809 10 8 partners7113_12809 partners7113_12819)))))

theorem coverRun7113 : (List.range' 7113 1).all checkCoverage=true :=
  cornerCoverage7113
set_option maxRecDepth 20000 in
theorem coverRun7114 : (List.range' 7114 2).all checkCoverage=true := indexed_coverage_range 7114 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7116_12714 : (List.range' 12714 5).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12719 : (List.range' 12719 5).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12724 : (List.range' 12724 5).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12729 : (List.range' 12729 5).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12734 : (List.range' 12734 5).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12739 : (List.range' 12739 5).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12744 : (List.range' 12744 5).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12749 : (List.range' 12749 10).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12759 : (List.range' 12759 10).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12769 : (List.range' 12769 10).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12779 : (List.range' 12779 10).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12789 : (List.range' 12789 10).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12799 : (List.range' 12799 10).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12809 : (List.range' 12809 10).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7116_12819 : (List.range' 12819 8).all (neighborCheck 7116)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7116 : (List.range' 7116 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7116 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7116_12714
        (checked_append 12719 5 5 partners7116_12719 partners7116_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7116_12729 partners7116_12734)
        (checked_append 12739 5 5 partners7116_12739 partners7116_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7116_12749 partners7116_12759)
        (checked_append 12769 10 10 partners7116_12769 partners7116_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7116_12789 partners7116_12799)
        (checked_append 12809 10 8 partners7116_12809 partners7116_12819)))))

theorem coverRun7116 : (List.range' 7116 1).all checkCoverage=true :=
  cornerCoverage7116
set_option maxRecDepth 20000 in
theorem coverRun7117 : (List.range' 7117 2).all checkCoverage=true := indexed_coverage_range 7117 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7119_12714 : (List.range' 12714 5).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12719 : (List.range' 12719 5).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12724 : (List.range' 12724 5).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12729 : (List.range' 12729 5).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12734 : (List.range' 12734 5).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12739 : (List.range' 12739 5).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12744 : (List.range' 12744 5).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12749 : (List.range' 12749 10).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12759 : (List.range' 12759 10).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12769 : (List.range' 12769 10).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12779 : (List.range' 12779 10).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12789 : (List.range' 12789 10).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12799 : (List.range' 12799 10).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12809 : (List.range' 12809 10).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7119_12819 : (List.range' 12819 8).all (neighborCheck 7119)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7119 : (List.range' 7119 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7119 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7119_12714
        (checked_append 12719 5 5 partners7119_12719 partners7119_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7119_12729 partners7119_12734)
        (checked_append 12739 5 5 partners7119_12739 partners7119_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7119_12749 partners7119_12759)
        (checked_append 12769 10 10 partners7119_12769 partners7119_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7119_12789 partners7119_12799)
        (checked_append 12809 10 8 partners7119_12809 partners7119_12819)))))

theorem coverRun7119 : (List.range' 7119 1).all checkCoverage=true :=
  cornerCoverage7119
set_option maxRecDepth 20000 in
theorem coverRun7120 : (List.range' 7120 2).all checkCoverage=true := indexed_coverage_range 7120 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar13_1 (a : Nat) (lo : 7110≤a) (hi : a<7122) : checkCoverage a=true := by
  by_cases s7116 : a<7116
  ·
    by_cases s7113 : a<7113
    ·
      by_cases s7111 : a<7111
      ·
        exact List.all_eq_true.mp coverRun7110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7111 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7114 : a<7114
      ·
        exact List.all_eq_true.mp coverRun7113 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7114 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7119 : a<7119
    ·
      by_cases s7117 : a<7117
      ·
        exact List.all_eq_true.mp coverRun7116 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7117 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7120 : a<7120
      ·
        exact List.all_eq_true.mp coverRun7119 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
