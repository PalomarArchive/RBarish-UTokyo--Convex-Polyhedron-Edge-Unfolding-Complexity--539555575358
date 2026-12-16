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
private theorem partners7122_12714 : (List.range' 12714 5).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12719 : (List.range' 12719 5).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12724 : (List.range' 12724 5).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12729 : (List.range' 12729 5).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12734 : (List.range' 12734 5).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12739 : (List.range' 12739 5).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12744 : (List.range' 12744 5).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12749 : (List.range' 12749 10).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12759 : (List.range' 12759 10).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12769 : (List.range' 12769 10).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12779 : (List.range' 12779 10).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12789 : (List.range' 12789 10).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12799 : (List.range' 12799 10).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12809 : (List.range' 12809 10).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7122_12819 : (List.range' 12819 8).all (neighborCheck 7122)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7122 : (List.range' 7122 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7122 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7122_12714
        (checked_append 12719 5 5 partners7122_12719 partners7122_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7122_12729 partners7122_12734)
        (checked_append 12739 5 5 partners7122_12739 partners7122_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7122_12749 partners7122_12759)
        (checked_append 12769 10 10 partners7122_12769 partners7122_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7122_12789 partners7122_12799)
        (checked_append 12809 10 8 partners7122_12809 partners7122_12819)))))

theorem coverRun7122 : (List.range' 7122 1).all checkCoverage=true :=
  cornerCoverage7122
set_option maxRecDepth 20000 in
theorem coverRun7123 : (List.range' 7123 2).all checkCoverage=true := indexed_coverage_range 7123 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7125_12714 : (List.range' 12714 5).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12719 : (List.range' 12719 5).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12724 : (List.range' 12724 5).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12729 : (List.range' 12729 5).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12734 : (List.range' 12734 5).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12739 : (List.range' 12739 5).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12744 : (List.range' 12744 5).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12749 : (List.range' 12749 10).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12759 : (List.range' 12759 10).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12769 : (List.range' 12769 10).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12779 : (List.range' 12779 10).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12789 : (List.range' 12789 10).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12799 : (List.range' 12799 10).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12809 : (List.range' 12809 10).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7125_12819 : (List.range' 12819 8).all (neighborCheck 7125)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7125 : (List.range' 7125 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7125 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7125_12714
        (checked_append 12719 5 5 partners7125_12719 partners7125_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7125_12729 partners7125_12734)
        (checked_append 12739 5 5 partners7125_12739 partners7125_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7125_12749 partners7125_12759)
        (checked_append 12769 10 10 partners7125_12769 partners7125_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7125_12789 partners7125_12799)
        (checked_append 12809 10 8 partners7125_12809 partners7125_12819)))))

theorem coverRun7125 : (List.range' 7125 1).all checkCoverage=true :=
  cornerCoverage7125
set_option maxRecDepth 20000 in
theorem coverRun7126 : (List.range' 7126 2).all checkCoverage=true := indexed_coverage_range 7126 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7128_12714 : (List.range' 12714 5).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12719 : (List.range' 12719 5).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12724 : (List.range' 12724 5).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12729 : (List.range' 12729 5).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12734 : (List.range' 12734 5).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12739 : (List.range' 12739 5).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12744 : (List.range' 12744 5).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12749 : (List.range' 12749 10).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12759 : (List.range' 12759 10).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12769 : (List.range' 12769 10).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12779 : (List.range' 12779 10).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12789 : (List.range' 12789 10).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12799 : (List.range' 12799 10).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12809 : (List.range' 12809 10).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7128_12819 : (List.range' 12819 8).all (neighborCheck 7128)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7128 : (List.range' 7128 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7128 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7128_12714
        (checked_append 12719 5 5 partners7128_12719 partners7128_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7128_12729 partners7128_12734)
        (checked_append 12739 5 5 partners7128_12739 partners7128_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7128_12749 partners7128_12759)
        (checked_append 12769 10 10 partners7128_12769 partners7128_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7128_12789 partners7128_12799)
        (checked_append 12809 10 8 partners7128_12809 partners7128_12819)))))

theorem coverRun7128 : (List.range' 7128 1).all checkCoverage=true :=
  cornerCoverage7128
set_option maxRecDepth 20000 in
theorem coverRun7129 : (List.range' 7129 2).all checkCoverage=true := indexed_coverage_range 7129 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7131_12714 : (List.range' 12714 5).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12719 : (List.range' 12719 5).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12724 : (List.range' 12724 5).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12729 : (List.range' 12729 5).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12734 : (List.range' 12734 5).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12739 : (List.range' 12739 5).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12744 : (List.range' 12744 5).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12749 : (List.range' 12749 10).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12759 : (List.range' 12759 10).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12769 : (List.range' 12769 10).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12779 : (List.range' 12779 10).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12789 : (List.range' 12789 10).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12799 : (List.range' 12799 10).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12809 : (List.range' 12809 10).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7131_12819 : (List.range' 12819 8).all (neighborCheck 7131)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7131 : (List.range' 7131 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7131 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7131_12714
        (checked_append 12719 5 5 partners7131_12719 partners7131_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7131_12729 partners7131_12734)
        (checked_append 12739 5 5 partners7131_12739 partners7131_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7131_12749 partners7131_12759)
        (checked_append 12769 10 10 partners7131_12769 partners7131_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7131_12789 partners7131_12799)
        (checked_append 12809 10 8 partners7131_12809 partners7131_12819)))))

theorem coverRun7131 : (List.range' 7131 1).all checkCoverage=true :=
  cornerCoverage7131
set_option maxRecDepth 20000 in
theorem coverRun7132 : (List.range' 7132 2).all checkCoverage=true := indexed_coverage_range 7132 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar13_2 (a : Nat) (lo : 7122≤a) (hi : a<7134) : checkCoverage a=true := by
  by_cases s7128 : a<7128
  ·
    by_cases s7125 : a<7125
    ·
      by_cases s7123 : a<7123
      ·
        exact List.all_eq_true.mp coverRun7122 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7123 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7126 : a<7126
      ·
        exact List.all_eq_true.mp coverRun7125 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7126 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7131 : a<7131
    ·
      by_cases s7129 : a<7129
      ·
        exact List.all_eq_true.mp coverRun7128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7129 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7132 : a<7132
      ·
        exact List.all_eq_true.mp coverRun7131 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun7132 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
