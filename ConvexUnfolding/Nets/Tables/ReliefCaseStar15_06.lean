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
private theorem partners8403_12714 : (List.range' 12714 5).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12719 : (List.range' 12719 5).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12724 : (List.range' 12724 5).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12729 : (List.range' 12729 5).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12734 : (List.range' 12734 5).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12739 : (List.range' 12739 5).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12744 : (List.range' 12744 5).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12749 : (List.range' 12749 10).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12759 : (List.range' 12759 10).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12769 : (List.range' 12769 10).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12779 : (List.range' 12779 10).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12789 : (List.range' 12789 10).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12799 : (List.range' 12799 10).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12809 : (List.range' 12809 10).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8403_12819 : (List.range' 12819 8).all (neighborCheck 8403)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8403 : (List.range' 8403 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8403 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8403_12714
        (checked_append 12719 5 5 partners8403_12719 partners8403_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8403_12729 partners8403_12734)
        (checked_append 12739 5 5 partners8403_12739 partners8403_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8403_12749 partners8403_12759)
        (checked_append 12769 10 10 partners8403_12769 partners8403_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8403_12789 partners8403_12799)
        (checked_append 12809 10 8 partners8403_12809 partners8403_12819)))))

theorem coverRun8403 : (List.range' 8403 1).all checkCoverage=true :=
  cornerCoverage8403
set_option maxRecDepth 20000 in
theorem coverRun8404 : (List.range' 8404 2).all checkCoverage=true := indexed_coverage_range 8404 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8406_12714 : (List.range' 12714 5).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12719 : (List.range' 12719 5).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12724 : (List.range' 12724 5).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12729 : (List.range' 12729 5).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12734 : (List.range' 12734 5).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12739 : (List.range' 12739 5).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12744 : (List.range' 12744 5).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12749 : (List.range' 12749 10).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12759 : (List.range' 12759 10).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12769 : (List.range' 12769 10).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12779 : (List.range' 12779 10).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12789 : (List.range' 12789 10).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12799 : (List.range' 12799 10).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12809 : (List.range' 12809 10).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8406_12819 : (List.range' 12819 8).all (neighborCheck 8406)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8406 : (List.range' 8406 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8406 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8406_12714
        (checked_append 12719 5 5 partners8406_12719 partners8406_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8406_12729 partners8406_12734)
        (checked_append 12739 5 5 partners8406_12739 partners8406_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8406_12749 partners8406_12759)
        (checked_append 12769 10 10 partners8406_12769 partners8406_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8406_12789 partners8406_12799)
        (checked_append 12809 10 8 partners8406_12809 partners8406_12819)))))

theorem coverRun8406 : (List.range' 8406 1).all checkCoverage=true :=
  cornerCoverage8406
set_option maxRecDepth 20000 in
theorem coverRun8407 : (List.range' 8407 2).all checkCoverage=true := indexed_coverage_range 8407 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8409_12714 : (List.range' 12714 5).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12719 : (List.range' 12719 5).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12724 : (List.range' 12724 5).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12729 : (List.range' 12729 5).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12734 : (List.range' 12734 5).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12739 : (List.range' 12739 5).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12744 : (List.range' 12744 5).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12749 : (List.range' 12749 10).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12759 : (List.range' 12759 10).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12769 : (List.range' 12769 10).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12779 : (List.range' 12779 10).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12789 : (List.range' 12789 10).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12799 : (List.range' 12799 10).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12809 : (List.range' 12809 10).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8409_12819 : (List.range' 12819 8).all (neighborCheck 8409)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8409 : (List.range' 8409 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8409 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8409_12714
        (checked_append 12719 5 5 partners8409_12719 partners8409_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8409_12729 partners8409_12734)
        (checked_append 12739 5 5 partners8409_12739 partners8409_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8409_12749 partners8409_12759)
        (checked_append 12769 10 10 partners8409_12769 partners8409_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8409_12789 partners8409_12799)
        (checked_append 12809 10 8 partners8409_12809 partners8409_12819)))))

theorem coverRun8409 : (List.range' 8409 1).all checkCoverage=true :=
  cornerCoverage8409
set_option maxRecDepth 20000 in
theorem coverRun8410 : (List.range' 8410 2).all checkCoverage=true := indexed_coverage_range 8410 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8412_12714 : (List.range' 12714 5).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12719 : (List.range' 12719 5).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12724 : (List.range' 12724 5).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12729 : (List.range' 12729 5).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12734 : (List.range' 12734 5).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12739 : (List.range' 12739 5).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12744 : (List.range' 12744 5).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12749 : (List.range' 12749 10).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12759 : (List.range' 12759 10).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12769 : (List.range' 12769 10).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12779 : (List.range' 12779 10).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12789 : (List.range' 12789 10).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12799 : (List.range' 12799 10).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12809 : (List.range' 12809 10).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8412_12819 : (List.range' 12819 8).all (neighborCheck 8412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8412 : (List.range' 8412 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8412 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8412_12714
        (checked_append 12719 5 5 partners8412_12719 partners8412_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8412_12729 partners8412_12734)
        (checked_append 12739 5 5 partners8412_12739 partners8412_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8412_12749 partners8412_12759)
        (checked_append 12769 10 10 partners8412_12769 partners8412_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8412_12789 partners8412_12799)
        (checked_append 12809 10 8 partners8412_12809 partners8412_12819)))))

theorem coverRun8412 : (List.range' 8412 1).all checkCoverage=true :=
  cornerCoverage8412
set_option maxRecDepth 20000 in
theorem coverRun8413 : (List.range' 8413 2).all checkCoverage=true := indexed_coverage_range 8413 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar15_6 (a : Nat) (lo : 8403≤a) (hi : a<8415) : checkCoverage a=true := by
  by_cases s8409 : a<8409
  ·
    by_cases s8406 : a<8406
    ·
      by_cases s8404 : a<8404
      ·
        exact List.all_eq_true.mp coverRun8403 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8404 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8407 : a<8407
      ·
        exact List.all_eq_true.mp coverRun8406 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8407 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8412 : a<8412
    ·
      by_cases s8410 : a<8410
      ·
        exact List.all_eq_true.mp coverRun8409 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8410 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8413 : a<8413
      ·
        exact List.all_eq_true.mp coverRun8412 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun8413 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
