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
private theorem partners13743_17287 : (List.range' 17287 5).all (neighborCheck 13743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13743_17292 : (List.range' 17292 5).all (neighborCheck 13743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13743_17297 : (List.range' 17297 5).all (neighborCheck 13743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13743_17302 : (List.range' 17302 9).all (neighborCheck 13743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13743_17311 : (List.range' 17311 10).all (neighborCheck 13743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13743_17321 : (List.range' 17321 10).all (neighborCheck 13743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13743_17331 : (List.range' 17331 10).all (neighborCheck 13743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13743_17341 : (List.range' 17341 10).all (neighborCheck 13743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13743_17351 : (List.range' 17351 10).all (neighborCheck 13743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13743_17361 : (List.range' 17361 4).all (neighborCheck 13743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13743 : (List.range' 13743 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13743 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13743_17287 partners13743_17292)
      (checked_append 17297 5 19
        partners13743_17297
        (checked_append 17302 9 10 partners13743_17302 partners13743_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13743_17321 partners13743_17331)
      (checked_append 17341 10 14
        partners13743_17341
        (checked_append 17351 10 4 partners13743_17351 partners13743_17361)))))

theorem coverRun13743 : (List.range' 13743 1).all checkCoverage=true :=
  cornerCoverage13743
set_option maxRecDepth 20000 in
theorem coverRun13744 : (List.range' 13744 2).all checkCoverage=true := indexed_coverage_range 13744 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13746_17287 : (List.range' 17287 5).all (neighborCheck 13746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13746_17292 : (List.range' 17292 5).all (neighborCheck 13746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13746_17297 : (List.range' 17297 5).all (neighborCheck 13746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13746_17302 : (List.range' 17302 9).all (neighborCheck 13746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13746_17311 : (List.range' 17311 10).all (neighborCheck 13746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13746_17321 : (List.range' 17321 10).all (neighborCheck 13746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13746_17331 : (List.range' 17331 10).all (neighborCheck 13746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13746_17341 : (List.range' 17341 10).all (neighborCheck 13746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13746_17351 : (List.range' 17351 10).all (neighborCheck 13746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13746_17361 : (List.range' 17361 4).all (neighborCheck 13746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13746 : (List.range' 13746 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13746 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13746_17287 partners13746_17292)
      (checked_append 17297 5 19
        partners13746_17297
        (checked_append 17302 9 10 partners13746_17302 partners13746_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13746_17321 partners13746_17331)
      (checked_append 17341 10 14
        partners13746_17341
        (checked_append 17351 10 4 partners13746_17351 partners13746_17361)))))

theorem coverRun13746 : (List.range' 13746 1).all checkCoverage=true :=
  cornerCoverage13746
set_option maxRecDepth 20000 in
theorem coverRun13747 : (List.range' 13747 2).all checkCoverage=true := indexed_coverage_range 13747 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13749_17287 : (List.range' 17287 5).all (neighborCheck 13749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13749_17292 : (List.range' 17292 5).all (neighborCheck 13749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13749_17297 : (List.range' 17297 5).all (neighborCheck 13749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13749_17302 : (List.range' 17302 9).all (neighborCheck 13749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13749_17311 : (List.range' 17311 10).all (neighborCheck 13749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13749_17321 : (List.range' 17321 10).all (neighborCheck 13749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13749_17331 : (List.range' 17331 10).all (neighborCheck 13749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13749_17341 : (List.range' 17341 10).all (neighborCheck 13749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13749_17351 : (List.range' 17351 10).all (neighborCheck 13749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13749_17361 : (List.range' 17361 4).all (neighborCheck 13749)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13749 : (List.range' 13749 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13749 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13749_17287 partners13749_17292)
      (checked_append 17297 5 19
        partners13749_17297
        (checked_append 17302 9 10 partners13749_17302 partners13749_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13749_17321 partners13749_17331)
      (checked_append 17341 10 14
        partners13749_17341
        (checked_append 17351 10 4 partners13749_17351 partners13749_17361)))))

theorem coverRun13749 : (List.range' 13749 1).all checkCoverage=true :=
  cornerCoverage13749
set_option maxRecDepth 20000 in
theorem coverRun13750 : (List.range' 13750 2).all checkCoverage=true := indexed_coverage_range 13750 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13752_17287 : (List.range' 17287 5).all (neighborCheck 13752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13752_17292 : (List.range' 17292 5).all (neighborCheck 13752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13752_17297 : (List.range' 17297 5).all (neighborCheck 13752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13752_17302 : (List.range' 17302 9).all (neighborCheck 13752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13752_17311 : (List.range' 17311 10).all (neighborCheck 13752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13752_17321 : (List.range' 17321 10).all (neighborCheck 13752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13752_17331 : (List.range' 17331 10).all (neighborCheck 13752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13752_17341 : (List.range' 17341 10).all (neighborCheck 13752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13752_17351 : (List.range' 17351 10).all (neighborCheck 13752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13752_17361 : (List.range' 17361 4).all (neighborCheck 13752)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13752 : (List.range' 13752 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13752 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13752_17287 partners13752_17292)
      (checked_append 17297 5 19
        partners13752_17297
        (checked_append 17302 9 10 partners13752_17302 partners13752_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13752_17321 partners13752_17331)
      (checked_append 17341 10 14
        partners13752_17341
        (checked_append 17351 10 4 partners13752_17351 partners13752_17361)))))

theorem coverRun13752 : (List.range' 13752 1).all checkCoverage=true :=
  cornerCoverage13752
set_option maxRecDepth 20000 in
theorem coverRun13753 : (List.range' 13753 2).all checkCoverage=true := indexed_coverage_range 13753 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13755_17287 : (List.range' 17287 5).all (neighborCheck 13755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13755_17292 : (List.range' 17292 5).all (neighborCheck 13755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13755_17297 : (List.range' 17297 5).all (neighborCheck 13755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13755_17302 : (List.range' 17302 9).all (neighborCheck 13755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13755_17311 : (List.range' 17311 10).all (neighborCheck 13755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13755_17321 : (List.range' 17321 10).all (neighborCheck 13755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13755_17331 : (List.range' 17331 10).all (neighborCheck 13755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13755_17341 : (List.range' 17341 10).all (neighborCheck 13755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13755_17351 : (List.range' 17351 10).all (neighborCheck 13755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13755_17361 : (List.range' 17361 4).all (neighborCheck 13755)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13755 : (List.range' 13755 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13755 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13755_17287 partners13755_17292)
      (checked_append 17297 5 19
        partners13755_17297
        (checked_append 17302 9 10 partners13755_17302 partners13755_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13755_17321 partners13755_17331)
      (checked_append 17341 10 14
        partners13755_17341
        (checked_append 17351 10 4 partners13755_17351 partners13755_17361)))))

theorem coverRun13755 : (List.range' 13755 1).all checkCoverage=true :=
  cornerCoverage13755
set_option maxRecDepth 20000 in
theorem coverRun13756 : (List.range' 13756 2).all checkCoverage=true := indexed_coverage_range 13756 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13758_17287 : (List.range' 17287 5).all (neighborCheck 13758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13758_17292 : (List.range' 17292 5).all (neighborCheck 13758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13758_17297 : (List.range' 17297 5).all (neighborCheck 13758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13758_17302 : (List.range' 17302 9).all (neighborCheck 13758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13758_17311 : (List.range' 17311 10).all (neighborCheck 13758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13758_17321 : (List.range' 17321 10).all (neighborCheck 13758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13758_17331 : (List.range' 17331 10).all (neighborCheck 13758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13758_17341 : (List.range' 17341 10).all (neighborCheck 13758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13758_17351 : (List.range' 17351 10).all (neighborCheck 13758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13758_17361 : (List.range' 17361 4).all (neighborCheck 13758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13758 : (List.range' 13758 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13758 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13758_17287 partners13758_17292)
      (checked_append 17297 5 19
        partners13758_17297
        (checked_append 17302 9 10 partners13758_17302 partners13758_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13758_17321 partners13758_17331)
      (checked_append 17341 10 14
        partners13758_17341
        (checked_append 17351 10 4 partners13758_17351 partners13758_17361)))))

theorem coverRun13758 : (List.range' 13758 1).all checkCoverage=true :=
  cornerCoverage13758
set_option maxRecDepth 20000 in
theorem coverRun13759 : (List.range' 13759 2).all checkCoverage=true := indexed_coverage_range 13759 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar25_2 (a : Nat) (lo : 13743≤a) (hi : a<13761) : checkCoverage a=true := by
  by_cases s13752 : a<13752
  ·
    by_cases s13747 : a<13747
    ·
      by_cases s13744 : a<13744
      ·
        exact List.all_eq_true.mp coverRun13743 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13746 : a<13746
        ·
          exact List.all_eq_true.mp coverRun13744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13746 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13749 : a<13749
      ·
        exact List.all_eq_true.mp coverRun13747 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13750 : a<13750
        ·
          exact List.all_eq_true.mp coverRun13749 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13756 : a<13756
    ·
      by_cases s13753 : a<13753
      ·
        exact List.all_eq_true.mp coverRun13752 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13755 : a<13755
        ·
          exact List.all_eq_true.mp coverRun13753 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13755 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13758 : a<13758
      ·
        exact List.all_eq_true.mp coverRun13756 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13759 : a<13759
        ·
          exact List.all_eq_true.mp coverRun13758 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13759 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
