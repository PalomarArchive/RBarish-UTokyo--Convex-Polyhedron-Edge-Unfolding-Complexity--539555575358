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
private theorem partners7134_12714 : (List.range' 12714 5).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12719 : (List.range' 12719 5).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12724 : (List.range' 12724 5).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12729 : (List.range' 12729 5).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12734 : (List.range' 12734 5).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12739 : (List.range' 12739 5).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12744 : (List.range' 12744 5).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12749 : (List.range' 12749 10).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12759 : (List.range' 12759 10).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12769 : (List.range' 12769 10).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12779 : (List.range' 12779 10).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12789 : (List.range' 12789 10).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12799 : (List.range' 12799 10).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12809 : (List.range' 12809 10).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7134_12819 : (List.range' 12819 8).all (neighborCheck 7134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7134 : (List.range' 7134 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7134 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7134_12714
        (checked_append 12719 5 5 partners7134_12719 partners7134_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7134_12729 partners7134_12734)
        (checked_append 12739 5 5 partners7134_12739 partners7134_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7134_12749 partners7134_12759)
        (checked_append 12769 10 10 partners7134_12769 partners7134_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7134_12789 partners7134_12799)
        (checked_append 12809 10 8 partners7134_12809 partners7134_12819)))))

theorem coverRun7134 : (List.range' 7134 1).all checkCoverage=true :=
  cornerCoverage7134
set_option maxRecDepth 20000 in
theorem coverRun7135 : (List.range' 7135 2).all checkCoverage=true := indexed_coverage_range 7135 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7137_12714 : (List.range' 12714 5).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12719 : (List.range' 12719 5).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12724 : (List.range' 12724 5).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12729 : (List.range' 12729 5).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12734 : (List.range' 12734 5).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12739 : (List.range' 12739 5).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12744 : (List.range' 12744 5).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12749 : (List.range' 12749 10).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12759 : (List.range' 12759 10).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12769 : (List.range' 12769 10).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12779 : (List.range' 12779 10).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12789 : (List.range' 12789 10).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12799 : (List.range' 12799 10).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12809 : (List.range' 12809 10).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7137_12819 : (List.range' 12819 8).all (neighborCheck 7137)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7137 : (List.range' 7137 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7137 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners7137_12714
        (checked_append 12719 5 5 partners7137_12719 partners7137_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners7137_12729 partners7137_12734)
        (checked_append 12739 5 5 partners7137_12739 partners7137_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners7137_12749 partners7137_12759)
        (checked_append 12769 10 10 partners7137_12769 partners7137_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners7137_12789 partners7137_12799)
        (checked_append 12809 10 8 partners7137_12809 partners7137_12819)))))

theorem coverRun7137 : (List.range' 7137 1).all checkCoverage=true :=
  cornerCoverage7137
set_option maxRecDepth 20000 in
theorem coverRun7138 : (List.range' 7138 16).all checkCoverage=true := indexed_coverage_range 7138 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7154 : (List.range' 7154 16).all checkCoverage=true := indexed_coverage_range 7154 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7170 : (List.range' 7170 16).all checkCoverage=true := indexed_coverage_range 7170 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7186 : (List.range' 7186 16).all checkCoverage=true := indexed_coverage_range 7186 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7202 : (List.range' 7202 16).all checkCoverage=true := indexed_coverage_range 7202 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7218 : (List.range' 7218 16).all checkCoverage=true := indexed_coverage_range 7218 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7234 : (List.range' 7234 16).all checkCoverage=true := indexed_coverage_range 7234 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7250 : (List.range' 7250 16).all checkCoverage=true := indexed_coverage_range 7250 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7266 : (List.range' 7266 16).all checkCoverage=true := indexed_coverage_range 7266 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7282 : (List.range' 7282 16).all checkCoverage=true := indexed_coverage_range 7282 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7298 : (List.range' 7298 16).all checkCoverage=true := indexed_coverage_range 7298 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar13_3 (a : Nat) (lo : 7134≤a) (hi : a<7314) : checkCoverage a=true := by
  by_cases s7202 : a<7202
  ·
    by_cases s7138 : a<7138
    ·
      by_cases s7135 : a<7135
      ·
        exact List.all_eq_true.mp coverRun7134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7137 : a<7137
        ·
          exact List.all_eq_true.mp coverRun7135 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7137 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7170 : a<7170
      ·
        by_cases s7154 : a<7154
        ·
          exact List.all_eq_true.mp coverRun7138 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7154 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7186 : a<7186
        ·
          exact List.all_eq_true.mp coverRun7170 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7186 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7250 : a<7250
    ·
      by_cases s7218 : a<7218
      ·
        exact List.all_eq_true.mp coverRun7202 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7234 : a<7234
        ·
          exact List.all_eq_true.mp coverRun7218 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7234 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7282 : a<7282
      ·
        by_cases s7266 : a<7266
        ·
          exact List.all_eq_true.mp coverRun7250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7266 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7298 : a<7298
        ·
          exact List.all_eq_true.mp coverRun7282 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
