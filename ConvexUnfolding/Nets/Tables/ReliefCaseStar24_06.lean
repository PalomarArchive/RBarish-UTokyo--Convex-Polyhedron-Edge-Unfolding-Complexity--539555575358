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
private theorem partners13392_17287 : (List.range' 17287 5).all (neighborCheck 13392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13392_17292 : (List.range' 17292 5).all (neighborCheck 13392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13392_17297 : (List.range' 17297 5).all (neighborCheck 13392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13392_17302 : (List.range' 17302 9).all (neighborCheck 13392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13392_17311 : (List.range' 17311 10).all (neighborCheck 13392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13392_17321 : (List.range' 17321 10).all (neighborCheck 13392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13392_17331 : (List.range' 17331 10).all (neighborCheck 13392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13392_17341 : (List.range' 17341 10).all (neighborCheck 13392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13392_17351 : (List.range' 17351 10).all (neighborCheck 13392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13392_17361 : (List.range' 17361 4).all (neighborCheck 13392)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13392 : (List.range' 13392 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13392 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13392_17287 partners13392_17292)
      (checked_append 17297 5 19
        partners13392_17297
        (checked_append 17302 9 10 partners13392_17302 partners13392_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13392_17321 partners13392_17331)
      (checked_append 17341 10 14
        partners13392_17341
        (checked_append 17351 10 4 partners13392_17351 partners13392_17361)))))

theorem coverRun13392 : (List.range' 13392 1).all checkCoverage=true :=
  cornerCoverage13392
set_option maxRecDepth 20000 in
theorem coverRun13393 : (List.range' 13393 2).all checkCoverage=true := indexed_coverage_range 13393 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13395_17287 : (List.range' 17287 5).all (neighborCheck 13395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13395_17292 : (List.range' 17292 5).all (neighborCheck 13395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13395_17297 : (List.range' 17297 5).all (neighborCheck 13395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13395_17302 : (List.range' 17302 9).all (neighborCheck 13395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13395_17311 : (List.range' 17311 10).all (neighborCheck 13395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13395_17321 : (List.range' 17321 10).all (neighborCheck 13395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13395_17331 : (List.range' 17331 10).all (neighborCheck 13395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13395_17341 : (List.range' 17341 10).all (neighborCheck 13395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13395_17351 : (List.range' 17351 10).all (neighborCheck 13395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13395_17361 : (List.range' 17361 4).all (neighborCheck 13395)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13395 : (List.range' 13395 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13395 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13395_17287 partners13395_17292)
      (checked_append 17297 5 19
        partners13395_17297
        (checked_append 17302 9 10 partners13395_17302 partners13395_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13395_17321 partners13395_17331)
      (checked_append 17341 10 14
        partners13395_17341
        (checked_append 17351 10 4 partners13395_17351 partners13395_17361)))))

theorem coverRun13395 : (List.range' 13395 1).all checkCoverage=true :=
  cornerCoverage13395
set_option maxRecDepth 20000 in
theorem coverRun13396 : (List.range' 13396 2).all checkCoverage=true := indexed_coverage_range 13396 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13398_17287 : (List.range' 17287 5).all (neighborCheck 13398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13398_17292 : (List.range' 17292 5).all (neighborCheck 13398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13398_17297 : (List.range' 17297 5).all (neighborCheck 13398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13398_17302 : (List.range' 17302 9).all (neighborCheck 13398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13398_17311 : (List.range' 17311 10).all (neighborCheck 13398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13398_17321 : (List.range' 17321 10).all (neighborCheck 13398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13398_17331 : (List.range' 17331 10).all (neighborCheck 13398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13398_17341 : (List.range' 17341 10).all (neighborCheck 13398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13398_17351 : (List.range' 17351 10).all (neighborCheck 13398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13398_17361 : (List.range' 17361 4).all (neighborCheck 13398)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13398 : (List.range' 13398 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13398 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13398_17287 partners13398_17292)
      (checked_append 17297 5 19
        partners13398_17297
        (checked_append 17302 9 10 partners13398_17302 partners13398_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13398_17321 partners13398_17331)
      (checked_append 17341 10 14
        partners13398_17341
        (checked_append 17351 10 4 partners13398_17351 partners13398_17361)))))

theorem coverRun13398 : (List.range' 13398 1).all checkCoverage=true :=
  cornerCoverage13398
set_option maxRecDepth 20000 in
theorem coverRun13399 : (List.range' 13399 16).all checkCoverage=true := indexed_coverage_range 13399 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13415 : (List.range' 13415 16).all checkCoverage=true := indexed_coverage_range 13415 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13431 : (List.range' 13431 16).all checkCoverage=true := indexed_coverage_range 13431 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13447 : (List.range' 13447 16).all checkCoverage=true := indexed_coverage_range 13447 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13463 : (List.range' 13463 16).all checkCoverage=true := indexed_coverage_range 13463 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13479 : (List.range' 13479 16).all checkCoverage=true := indexed_coverage_range 13479 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13495 : (List.range' 13495 5).all checkCoverage=true := indexed_coverage_range 13495 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar24_6 (a : Nat) (lo : 13392≤a) (hi : a<13500) : checkCoverage a=true := by
  by_cases s13415 : a<13415
  ·
    by_cases s13396 : a<13396
    ·
      by_cases s13393 : a<13393
      ·
        exact List.all_eq_true.mp coverRun13392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13395 : a<13395
        ·
          exact List.all_eq_true.mp coverRun13393 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13395 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13398 : a<13398
      ·
        exact List.all_eq_true.mp coverRun13396 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13399 : a<13399
        ·
          exact List.all_eq_true.mp coverRun13398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13399 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13463 : a<13463
    ·
      by_cases s13431 : a<13431
      ·
        exact List.all_eq_true.mp coverRun13415 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13447 : a<13447
        ·
          exact List.all_eq_true.mp coverRun13431 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13447 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13479 : a<13479
      ·
        exact List.all_eq_true.mp coverRun13463 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13495 : a<13495
        ·
          exact List.all_eq_true.mp coverRun13479 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13495 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
