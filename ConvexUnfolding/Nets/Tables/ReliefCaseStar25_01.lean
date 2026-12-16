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
theorem coverRun13680 : (List.range' 13680 16).all checkCoverage=true := indexed_coverage_range 13680 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13696 : (List.range' 13696 9).all checkCoverage=true := indexed_coverage_range 13696 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13705_17287 : (List.range' 17287 5).all (neighborCheck 13705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13705_17292 : (List.range' 17292 5).all (neighborCheck 13705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13705_17297 : (List.range' 17297 5).all (neighborCheck 13705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13705_17302 : (List.range' 17302 9).all (neighborCheck 13705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13705_17311 : (List.range' 17311 10).all (neighborCheck 13705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13705_17321 : (List.range' 17321 10).all (neighborCheck 13705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13705_17331 : (List.range' 17331 10).all (neighborCheck 13705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13705_17341 : (List.range' 17341 10).all (neighborCheck 13705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13705_17351 : (List.range' 17351 10).all (neighborCheck 13705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13705_17361 : (List.range' 17361 4).all (neighborCheck 13705)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13705 : (List.range' 13705 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13705 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13705_17287 partners13705_17292)
      (checked_append 17297 5 19
        partners13705_17297
        (checked_append 17302 9 10 partners13705_17302 partners13705_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13705_17321 partners13705_17331)
      (checked_append 17341 10 14
        partners13705_17341
        (checked_append 17351 10 4 partners13705_17351 partners13705_17361)))))

theorem coverRun13705 : (List.range' 13705 1).all checkCoverage=true :=
  cornerCoverage13705
set_option maxRecDepth 20000 in
theorem coverRun13706 : (List.range' 13706 16).all checkCoverage=true := indexed_coverage_range 13706 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13722 : (List.range' 13722 6).all checkCoverage=true := indexed_coverage_range 13722 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13728_17287 : (List.range' 17287 5).all (neighborCheck 13728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13728_17292 : (List.range' 17292 5).all (neighborCheck 13728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13728_17297 : (List.range' 17297 5).all (neighborCheck 13728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13728_17302 : (List.range' 17302 9).all (neighborCheck 13728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13728_17311 : (List.range' 17311 10).all (neighborCheck 13728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13728_17321 : (List.range' 17321 10).all (neighborCheck 13728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13728_17331 : (List.range' 17331 10).all (neighborCheck 13728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13728_17341 : (List.range' 17341 10).all (neighborCheck 13728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13728_17351 : (List.range' 17351 10).all (neighborCheck 13728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13728_17361 : (List.range' 17361 4).all (neighborCheck 13728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13728 : (List.range' 13728 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13728 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13728_17287 partners13728_17292)
      (checked_append 17297 5 19
        partners13728_17297
        (checked_append 17302 9 10 partners13728_17302 partners13728_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13728_17321 partners13728_17331)
      (checked_append 17341 10 14
        partners13728_17341
        (checked_append 17351 10 4 partners13728_17351 partners13728_17361)))))

theorem coverRun13728 : (List.range' 13728 1).all checkCoverage=true :=
  cornerCoverage13728
set_option maxRecDepth 20000 in
theorem coverRun13729 : (List.range' 13729 2).all checkCoverage=true := indexed_coverage_range 13729 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13731_17287 : (List.range' 17287 5).all (neighborCheck 13731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13731_17292 : (List.range' 17292 5).all (neighborCheck 13731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13731_17297 : (List.range' 17297 5).all (neighborCheck 13731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13731_17302 : (List.range' 17302 9).all (neighborCheck 13731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13731_17311 : (List.range' 17311 10).all (neighborCheck 13731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13731_17321 : (List.range' 17321 10).all (neighborCheck 13731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13731_17331 : (List.range' 17331 10).all (neighborCheck 13731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13731_17341 : (List.range' 17341 10).all (neighborCheck 13731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13731_17351 : (List.range' 17351 10).all (neighborCheck 13731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13731_17361 : (List.range' 17361 4).all (neighborCheck 13731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13731 : (List.range' 13731 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13731 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13731_17287 partners13731_17292)
      (checked_append 17297 5 19
        partners13731_17297
        (checked_append 17302 9 10 partners13731_17302 partners13731_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13731_17321 partners13731_17331)
      (checked_append 17341 10 14
        partners13731_17341
        (checked_append 17351 10 4 partners13731_17351 partners13731_17361)))))

theorem coverRun13731 : (List.range' 13731 1).all checkCoverage=true :=
  cornerCoverage13731
set_option maxRecDepth 20000 in
theorem coverRun13732 : (List.range' 13732 2).all checkCoverage=true := indexed_coverage_range 13732 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13734_17287 : (List.range' 17287 5).all (neighborCheck 13734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13734_17292 : (List.range' 17292 5).all (neighborCheck 13734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13734_17297 : (List.range' 17297 5).all (neighborCheck 13734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13734_17302 : (List.range' 17302 9).all (neighborCheck 13734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13734_17311 : (List.range' 17311 10).all (neighborCheck 13734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13734_17321 : (List.range' 17321 10).all (neighborCheck 13734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13734_17331 : (List.range' 17331 10).all (neighborCheck 13734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13734_17341 : (List.range' 17341 10).all (neighborCheck 13734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13734_17351 : (List.range' 17351 10).all (neighborCheck 13734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13734_17361 : (List.range' 17361 4).all (neighborCheck 13734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13734 : (List.range' 13734 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13734 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13734_17287 partners13734_17292)
      (checked_append 17297 5 19
        partners13734_17297
        (checked_append 17302 9 10 partners13734_17302 partners13734_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13734_17321 partners13734_17331)
      (checked_append 17341 10 14
        partners13734_17341
        (checked_append 17351 10 4 partners13734_17351 partners13734_17361)))))

theorem coverRun13734 : (List.range' 13734 1).all checkCoverage=true :=
  cornerCoverage13734
set_option maxRecDepth 20000 in
theorem coverRun13735 : (List.range' 13735 2).all checkCoverage=true := indexed_coverage_range 13735 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13737_17287 : (List.range' 17287 5).all (neighborCheck 13737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13737_17292 : (List.range' 17292 5).all (neighborCheck 13737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13737_17297 : (List.range' 17297 5).all (neighborCheck 13737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13737_17302 : (List.range' 17302 9).all (neighborCheck 13737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13737_17311 : (List.range' 17311 10).all (neighborCheck 13737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13737_17321 : (List.range' 17321 10).all (neighborCheck 13737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13737_17331 : (List.range' 17331 10).all (neighborCheck 13737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13737_17341 : (List.range' 17341 10).all (neighborCheck 13737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13737_17351 : (List.range' 17351 10).all (neighborCheck 13737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13737_17361 : (List.range' 17361 4).all (neighborCheck 13737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13737 : (List.range' 13737 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13737 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13737_17287 partners13737_17292)
      (checked_append 17297 5 19
        partners13737_17297
        (checked_append 17302 9 10 partners13737_17302 partners13737_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13737_17321 partners13737_17331)
      (checked_append 17341 10 14
        partners13737_17341
        (checked_append 17351 10 4 partners13737_17351 partners13737_17361)))))

theorem coverRun13737 : (List.range' 13737 1).all checkCoverage=true :=
  cornerCoverage13737
set_option maxRecDepth 20000 in
theorem coverRun13738 : (List.range' 13738 2).all checkCoverage=true := indexed_coverage_range 13738 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13740_17287 : (List.range' 17287 5).all (neighborCheck 13740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13740_17292 : (List.range' 17292 5).all (neighborCheck 13740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13740_17297 : (List.range' 17297 5).all (neighborCheck 13740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13740_17302 : (List.range' 17302 9).all (neighborCheck 13740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13740_17311 : (List.range' 17311 10).all (neighborCheck 13740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13740_17321 : (List.range' 17321 10).all (neighborCheck 13740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13740_17331 : (List.range' 17331 10).all (neighborCheck 13740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13740_17341 : (List.range' 17341 10).all (neighborCheck 13740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13740_17351 : (List.range' 17351 10).all (neighborCheck 13740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13740_17361 : (List.range' 17361 4).all (neighborCheck 13740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13740 : (List.range' 13740 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13740 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13740_17287 partners13740_17292)
      (checked_append 17297 5 19
        partners13740_17297
        (checked_append 17302 9 10 partners13740_17302 partners13740_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13740_17321 partners13740_17331)
      (checked_append 17341 10 14
        partners13740_17341
        (checked_append 17351 10 4 partners13740_17351 partners13740_17361)))))

theorem coverRun13740 : (List.range' 13740 1).all checkCoverage=true :=
  cornerCoverage13740
set_option maxRecDepth 20000 in
theorem coverRun13741 : (List.range' 13741 2).all checkCoverage=true := indexed_coverage_range 13741 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar25_1 (a : Nat) (lo : 13680≤a) (hi : a<13743) : checkCoverage a=true := by
  by_cases s13731 : a<13731
  ·
    by_cases s13706 : a<13706
    ·
      by_cases s13696 : a<13696
      ·
        exact List.all_eq_true.mp coverRun13680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13705 : a<13705
        ·
          exact List.all_eq_true.mp coverRun13696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13705 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13728 : a<13728
      ·
        by_cases s13722 : a<13722
        ·
          exact List.all_eq_true.mp coverRun13706 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13722 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13729 : a<13729
        ·
          exact List.all_eq_true.mp coverRun13728 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13729 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13737 : a<13737
    ·
      by_cases s13734 : a<13734
      ·
        by_cases s13732 : a<13732
        ·
          exact List.all_eq_true.mp coverRun13731 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13732 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13735 : a<13735
        ·
          exact List.all_eq_true.mp coverRun13734 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13735 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13740 : a<13740
      ·
        by_cases s13738 : a<13738
        ·
          exact List.all_eq_true.mp coverRun13737 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13738 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13741 : a<13741
        ·
          exact List.all_eq_true.mp coverRun13740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13741 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
