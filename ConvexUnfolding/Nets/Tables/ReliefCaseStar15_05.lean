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
private theorem partners8391_12714 : (List.range' 12714 5).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12719 : (List.range' 12719 5).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12724 : (List.range' 12724 5).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12729 : (List.range' 12729 5).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12734 : (List.range' 12734 5).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12739 : (List.range' 12739 5).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12744 : (List.range' 12744 5).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12749 : (List.range' 12749 10).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12759 : (List.range' 12759 10).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12769 : (List.range' 12769 10).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12779 : (List.range' 12779 10).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12789 : (List.range' 12789 10).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12799 : (List.range' 12799 10).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12809 : (List.range' 12809 10).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8391_12819 : (List.range' 12819 8).all (neighborCheck 8391)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8391 : (List.range' 8391 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8391 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8391_12714
        (checked_append 12719 5 5 partners8391_12719 partners8391_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8391_12729 partners8391_12734)
        (checked_append 12739 5 5 partners8391_12739 partners8391_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8391_12749 partners8391_12759)
        (checked_append 12769 10 10 partners8391_12769 partners8391_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8391_12789 partners8391_12799)
        (checked_append 12809 10 8 partners8391_12809 partners8391_12819)))))

theorem coverRun8391 : (List.range' 8391 1).all checkCoverage=true :=
  cornerCoverage8391
set_option maxRecDepth 20000 in
theorem coverRun8392 : (List.range' 8392 2).all checkCoverage=true := indexed_coverage_range 8392 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8394_12714 : (List.range' 12714 5).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12719 : (List.range' 12719 5).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12724 : (List.range' 12724 5).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12729 : (List.range' 12729 5).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12734 : (List.range' 12734 5).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12739 : (List.range' 12739 5).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12744 : (List.range' 12744 5).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12749 : (List.range' 12749 10).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12759 : (List.range' 12759 10).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12769 : (List.range' 12769 10).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12779 : (List.range' 12779 10).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12789 : (List.range' 12789 10).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12799 : (List.range' 12799 10).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12809 : (List.range' 12809 10).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8394_12819 : (List.range' 12819 8).all (neighborCheck 8394)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8394 : (List.range' 8394 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8394 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8394_12714
        (checked_append 12719 5 5 partners8394_12719 partners8394_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8394_12729 partners8394_12734)
        (checked_append 12739 5 5 partners8394_12739 partners8394_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8394_12749 partners8394_12759)
        (checked_append 12769 10 10 partners8394_12769 partners8394_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8394_12789 partners8394_12799)
        (checked_append 12809 10 8 partners8394_12809 partners8394_12819)))))

theorem coverRun8394 : (List.range' 8394 1).all checkCoverage=true :=
  cornerCoverage8394
set_option maxRecDepth 20000 in
theorem coverRun8395 : (List.range' 8395 2).all checkCoverage=true := indexed_coverage_range 8395 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8397_12714 : (List.range' 12714 5).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12719 : (List.range' 12719 5).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12724 : (List.range' 12724 5).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12729 : (List.range' 12729 5).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12734 : (List.range' 12734 5).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12739 : (List.range' 12739 5).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12744 : (List.range' 12744 5).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12749 : (List.range' 12749 10).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12759 : (List.range' 12759 10).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12769 : (List.range' 12769 10).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12779 : (List.range' 12779 10).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12789 : (List.range' 12789 10).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12799 : (List.range' 12799 10).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12809 : (List.range' 12809 10).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8397_12819 : (List.range' 12819 8).all (neighborCheck 8397)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8397 : (List.range' 8397 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8397 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8397_12714
        (checked_append 12719 5 5 partners8397_12719 partners8397_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8397_12729 partners8397_12734)
        (checked_append 12739 5 5 partners8397_12739 partners8397_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8397_12749 partners8397_12759)
        (checked_append 12769 10 10 partners8397_12769 partners8397_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8397_12789 partners8397_12799)
        (checked_append 12809 10 8 partners8397_12809 partners8397_12819)))))

theorem coverRun8397 : (List.range' 8397 1).all checkCoverage=true :=
  cornerCoverage8397
set_option maxRecDepth 20000 in
theorem coverRun8398 : (List.range' 8398 2).all checkCoverage=true := indexed_coverage_range 8398 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8400_12714 : (List.range' 12714 5).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12719 : (List.range' 12719 5).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12724 : (List.range' 12724 5).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12729 : (List.range' 12729 5).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12734 : (List.range' 12734 5).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12739 : (List.range' 12739 5).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12744 : (List.range' 12744 5).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12749 : (List.range' 12749 10).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12759 : (List.range' 12759 10).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12769 : (List.range' 12769 10).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12779 : (List.range' 12779 10).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12789 : (List.range' 12789 10).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12799 : (List.range' 12799 10).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12809 : (List.range' 12809 10).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8400_12819 : (List.range' 12819 8).all (neighborCheck 8400)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8400 : (List.range' 8400 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8400 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8400_12714
        (checked_append 12719 5 5 partners8400_12719 partners8400_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8400_12729 partners8400_12734)
        (checked_append 12739 5 5 partners8400_12739 partners8400_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8400_12749 partners8400_12759)
        (checked_append 12769 10 10 partners8400_12769 partners8400_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8400_12789 partners8400_12799)
        (checked_append 12809 10 8 partners8400_12809 partners8400_12819)))))

theorem coverRun8400 : (List.range' 8400 1).all checkCoverage=true :=
  cornerCoverage8400
set_option maxRecDepth 20000 in
theorem coverRun8401 : (List.range' 8401 2).all checkCoverage=true := indexed_coverage_range 8401 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar15_5 (a : Nat) (lo : 8391≤a) (hi : a<8403) : checkCoverage a=true := by
  by_cases s8397 : a<8397
  ·
    by_cases s8394 : a<8394
    ·
      by_cases s8392 : a<8392
      ·
        exact List.all_eq_true.mp coverRun8391 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8395 : a<8395
      ·
        exact List.all_eq_true.mp coverRun8394 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8395 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8400 : a<8400
    ·
      by_cases s8398 : a<8398
      ·
        exact List.all_eq_true.mp coverRun8397 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8401 : a<8401
      ·
        exact List.all_eq_true.mp coverRun8400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8401 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
