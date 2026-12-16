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
private theorem partners8379_12714 : (List.range' 12714 5).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12719 : (List.range' 12719 5).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12724 : (List.range' 12724 5).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12729 : (List.range' 12729 5).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12734 : (List.range' 12734 5).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12739 : (List.range' 12739 5).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12744 : (List.range' 12744 5).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12749 : (List.range' 12749 10).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12759 : (List.range' 12759 10).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12769 : (List.range' 12769 10).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12779 : (List.range' 12779 10).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12789 : (List.range' 12789 10).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12799 : (List.range' 12799 10).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12809 : (List.range' 12809 10).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8379_12819 : (List.range' 12819 8).all (neighborCheck 8379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8379 : (List.range' 8379 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8379 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8379_12714
        (checked_append 12719 5 5 partners8379_12719 partners8379_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8379_12729 partners8379_12734)
        (checked_append 12739 5 5 partners8379_12739 partners8379_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8379_12749 partners8379_12759)
        (checked_append 12769 10 10 partners8379_12769 partners8379_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8379_12789 partners8379_12799)
        (checked_append 12809 10 8 partners8379_12809 partners8379_12819)))))

theorem coverRun8379 : (List.range' 8379 1).all checkCoverage=true :=
  cornerCoverage8379
set_option maxRecDepth 20000 in
theorem coverRun8380 : (List.range' 8380 2).all checkCoverage=true := indexed_coverage_range 8380 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8382_12714 : (List.range' 12714 5).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12719 : (List.range' 12719 5).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12724 : (List.range' 12724 5).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12729 : (List.range' 12729 5).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12734 : (List.range' 12734 5).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12739 : (List.range' 12739 5).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12744 : (List.range' 12744 5).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12749 : (List.range' 12749 10).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12759 : (List.range' 12759 10).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12769 : (List.range' 12769 10).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12779 : (List.range' 12779 10).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12789 : (List.range' 12789 10).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12799 : (List.range' 12799 10).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12809 : (List.range' 12809 10).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8382_12819 : (List.range' 12819 8).all (neighborCheck 8382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8382 : (List.range' 8382 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8382 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8382_12714
        (checked_append 12719 5 5 partners8382_12719 partners8382_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8382_12729 partners8382_12734)
        (checked_append 12739 5 5 partners8382_12739 partners8382_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8382_12749 partners8382_12759)
        (checked_append 12769 10 10 partners8382_12769 partners8382_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8382_12789 partners8382_12799)
        (checked_append 12809 10 8 partners8382_12809 partners8382_12819)))))

theorem coverRun8382 : (List.range' 8382 1).all checkCoverage=true :=
  cornerCoverage8382
set_option maxRecDepth 20000 in
theorem coverRun8383 : (List.range' 8383 2).all checkCoverage=true := indexed_coverage_range 8383 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8385_12714 : (List.range' 12714 5).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12719 : (List.range' 12719 5).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12724 : (List.range' 12724 5).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12729 : (List.range' 12729 5).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12734 : (List.range' 12734 5).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12739 : (List.range' 12739 5).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12744 : (List.range' 12744 5).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12749 : (List.range' 12749 10).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12759 : (List.range' 12759 10).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12769 : (List.range' 12769 10).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12779 : (List.range' 12779 10).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12789 : (List.range' 12789 10).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12799 : (List.range' 12799 10).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12809 : (List.range' 12809 10).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8385_12819 : (List.range' 12819 8).all (neighborCheck 8385)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8385 : (List.range' 8385 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8385 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8385_12714
        (checked_append 12719 5 5 partners8385_12719 partners8385_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8385_12729 partners8385_12734)
        (checked_append 12739 5 5 partners8385_12739 partners8385_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8385_12749 partners8385_12759)
        (checked_append 12769 10 10 partners8385_12769 partners8385_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8385_12789 partners8385_12799)
        (checked_append 12809 10 8 partners8385_12809 partners8385_12819)))))

theorem coverRun8385 : (List.range' 8385 1).all checkCoverage=true :=
  cornerCoverage8385
set_option maxRecDepth 20000 in
theorem coverRun8386 : (List.range' 8386 2).all checkCoverage=true := indexed_coverage_range 8386 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8388_12714 : (List.range' 12714 5).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12719 : (List.range' 12719 5).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12724 : (List.range' 12724 5).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12729 : (List.range' 12729 5).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12734 : (List.range' 12734 5).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12739 : (List.range' 12739 5).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12744 : (List.range' 12744 5).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12749 : (List.range' 12749 10).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12759 : (List.range' 12759 10).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12769 : (List.range' 12769 10).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12779 : (List.range' 12779 10).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12789 : (List.range' 12789 10).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12799 : (List.range' 12799 10).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12809 : (List.range' 12809 10).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8388_12819 : (List.range' 12819 8).all (neighborCheck 8388)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8388 : (List.range' 8388 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8388 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8388_12714
        (checked_append 12719 5 5 partners8388_12719 partners8388_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8388_12729 partners8388_12734)
        (checked_append 12739 5 5 partners8388_12739 partners8388_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8388_12749 partners8388_12759)
        (checked_append 12769 10 10 partners8388_12769 partners8388_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8388_12789 partners8388_12799)
        (checked_append 12809 10 8 partners8388_12809 partners8388_12819)))))

theorem coverRun8388 : (List.range' 8388 1).all checkCoverage=true :=
  cornerCoverage8388
set_option maxRecDepth 20000 in
theorem coverRun8389 : (List.range' 8389 2).all checkCoverage=true := indexed_coverage_range 8389 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar15_4 (a : Nat) (lo : 8379≤a) (hi : a<8391) : checkCoverage a=true := by
  by_cases s8385 : a<8385
  ·
    by_cases s8382 : a<8382
    ·
      by_cases s8380 : a<8380
      ·
        exact List.all_eq_true.mp coverRun8379 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8383 : a<8383
      ·
        exact List.all_eq_true.mp coverRun8382 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8383 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8388 : a<8388
    ·
      by_cases s8386 : a<8386
      ·
        exact List.all_eq_true.mp coverRun8385 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8386 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8389 : a<8389
      ·
        exact List.all_eq_true.mp coverRun8388 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8389 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
