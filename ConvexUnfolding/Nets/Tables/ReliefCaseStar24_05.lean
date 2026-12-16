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
private theorem partners13374_17287 : (List.range' 17287 5).all (neighborCheck 13374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13374_17292 : (List.range' 17292 5).all (neighborCheck 13374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13374_17297 : (List.range' 17297 5).all (neighborCheck 13374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13374_17302 : (List.range' 17302 9).all (neighborCheck 13374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13374_17311 : (List.range' 17311 10).all (neighborCheck 13374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13374_17321 : (List.range' 17321 10).all (neighborCheck 13374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13374_17331 : (List.range' 17331 10).all (neighborCheck 13374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13374_17341 : (List.range' 17341 10).all (neighborCheck 13374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13374_17351 : (List.range' 17351 10).all (neighborCheck 13374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13374_17361 : (List.range' 17361 4).all (neighborCheck 13374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13374 : (List.range' 13374 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13374 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13374_17287 partners13374_17292)
      (checked_append 17297 5 19
        partners13374_17297
        (checked_append 17302 9 10 partners13374_17302 partners13374_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13374_17321 partners13374_17331)
      (checked_append 17341 10 14
        partners13374_17341
        (checked_append 17351 10 4 partners13374_17351 partners13374_17361)))))

theorem coverRun13374 : (List.range' 13374 1).all checkCoverage=true :=
  cornerCoverage13374
set_option maxRecDepth 20000 in
theorem coverRun13375 : (List.range' 13375 2).all checkCoverage=true := indexed_coverage_range 13375 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13377_17287 : (List.range' 17287 5).all (neighborCheck 13377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13377_17292 : (List.range' 17292 5).all (neighborCheck 13377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13377_17297 : (List.range' 17297 5).all (neighborCheck 13377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13377_17302 : (List.range' 17302 9).all (neighborCheck 13377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13377_17311 : (List.range' 17311 10).all (neighborCheck 13377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13377_17321 : (List.range' 17321 10).all (neighborCheck 13377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13377_17331 : (List.range' 17331 10).all (neighborCheck 13377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13377_17341 : (List.range' 17341 10).all (neighborCheck 13377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13377_17351 : (List.range' 17351 10).all (neighborCheck 13377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13377_17361 : (List.range' 17361 4).all (neighborCheck 13377)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13377 : (List.range' 13377 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13377 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13377_17287 partners13377_17292)
      (checked_append 17297 5 19
        partners13377_17297
        (checked_append 17302 9 10 partners13377_17302 partners13377_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13377_17321 partners13377_17331)
      (checked_append 17341 10 14
        partners13377_17341
        (checked_append 17351 10 4 partners13377_17351 partners13377_17361)))))

theorem coverRun13377 : (List.range' 13377 1).all checkCoverage=true :=
  cornerCoverage13377
set_option maxRecDepth 20000 in
theorem coverRun13378 : (List.range' 13378 2).all checkCoverage=true := indexed_coverage_range 13378 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13380_17287 : (List.range' 17287 5).all (neighborCheck 13380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13380_17292 : (List.range' 17292 5).all (neighborCheck 13380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13380_17297 : (List.range' 17297 5).all (neighborCheck 13380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13380_17302 : (List.range' 17302 9).all (neighborCheck 13380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13380_17311 : (List.range' 17311 10).all (neighborCheck 13380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13380_17321 : (List.range' 17321 10).all (neighborCheck 13380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13380_17331 : (List.range' 17331 10).all (neighborCheck 13380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13380_17341 : (List.range' 17341 10).all (neighborCheck 13380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13380_17351 : (List.range' 17351 10).all (neighborCheck 13380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13380_17361 : (List.range' 17361 4).all (neighborCheck 13380)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13380 : (List.range' 13380 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13380 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13380_17287 partners13380_17292)
      (checked_append 17297 5 19
        partners13380_17297
        (checked_append 17302 9 10 partners13380_17302 partners13380_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13380_17321 partners13380_17331)
      (checked_append 17341 10 14
        partners13380_17341
        (checked_append 17351 10 4 partners13380_17351 partners13380_17361)))))

theorem coverRun13380 : (List.range' 13380 1).all checkCoverage=true :=
  cornerCoverage13380
set_option maxRecDepth 20000 in
theorem coverRun13381 : (List.range' 13381 2).all checkCoverage=true := indexed_coverage_range 13381 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13383_17287 : (List.range' 17287 5).all (neighborCheck 13383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13383_17292 : (List.range' 17292 5).all (neighborCheck 13383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13383_17297 : (List.range' 17297 5).all (neighborCheck 13383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13383_17302 : (List.range' 17302 9).all (neighborCheck 13383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13383_17311 : (List.range' 17311 10).all (neighborCheck 13383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13383_17321 : (List.range' 17321 10).all (neighborCheck 13383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13383_17331 : (List.range' 17331 10).all (neighborCheck 13383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13383_17341 : (List.range' 17341 10).all (neighborCheck 13383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13383_17351 : (List.range' 17351 10).all (neighborCheck 13383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13383_17361 : (List.range' 17361 4).all (neighborCheck 13383)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13383 : (List.range' 13383 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13383 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13383_17287 partners13383_17292)
      (checked_append 17297 5 19
        partners13383_17297
        (checked_append 17302 9 10 partners13383_17302 partners13383_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13383_17321 partners13383_17331)
      (checked_append 17341 10 14
        partners13383_17341
        (checked_append 17351 10 4 partners13383_17351 partners13383_17361)))))

theorem coverRun13383 : (List.range' 13383 1).all checkCoverage=true :=
  cornerCoverage13383
set_option maxRecDepth 20000 in
theorem coverRun13384 : (List.range' 13384 2).all checkCoverage=true := indexed_coverage_range 13384 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13386_17287 : (List.range' 17287 5).all (neighborCheck 13386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13386_17292 : (List.range' 17292 5).all (neighborCheck 13386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13386_17297 : (List.range' 17297 5).all (neighborCheck 13386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13386_17302 : (List.range' 17302 9).all (neighborCheck 13386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13386_17311 : (List.range' 17311 10).all (neighborCheck 13386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13386_17321 : (List.range' 17321 10).all (neighborCheck 13386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13386_17331 : (List.range' 17331 10).all (neighborCheck 13386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13386_17341 : (List.range' 17341 10).all (neighborCheck 13386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13386_17351 : (List.range' 17351 10).all (neighborCheck 13386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13386_17361 : (List.range' 17361 4).all (neighborCheck 13386)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13386 : (List.range' 13386 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13386 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13386_17287 partners13386_17292)
      (checked_append 17297 5 19
        partners13386_17297
        (checked_append 17302 9 10 partners13386_17302 partners13386_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13386_17321 partners13386_17331)
      (checked_append 17341 10 14
        partners13386_17341
        (checked_append 17351 10 4 partners13386_17351 partners13386_17361)))))

theorem coverRun13386 : (List.range' 13386 1).all checkCoverage=true :=
  cornerCoverage13386
set_option maxRecDepth 20000 in
theorem coverRun13387 : (List.range' 13387 2).all checkCoverage=true := indexed_coverage_range 13387 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13389_17287 : (List.range' 17287 5).all (neighborCheck 13389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13389_17292 : (List.range' 17292 5).all (neighborCheck 13389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13389_17297 : (List.range' 17297 5).all (neighborCheck 13389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13389_17302 : (List.range' 17302 9).all (neighborCheck 13389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13389_17311 : (List.range' 17311 10).all (neighborCheck 13389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13389_17321 : (List.range' 17321 10).all (neighborCheck 13389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13389_17331 : (List.range' 17331 10).all (neighborCheck 13389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13389_17341 : (List.range' 17341 10).all (neighborCheck 13389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13389_17351 : (List.range' 17351 10).all (neighborCheck 13389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13389_17361 : (List.range' 17361 4).all (neighborCheck 13389)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13389 : (List.range' 13389 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13389 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13389_17287 partners13389_17292)
      (checked_append 17297 5 19
        partners13389_17297
        (checked_append 17302 9 10 partners13389_17302 partners13389_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13389_17321 partners13389_17331)
      (checked_append 17341 10 14
        partners13389_17341
        (checked_append 17351 10 4 partners13389_17351 partners13389_17361)))))

theorem coverRun13389 : (List.range' 13389 1).all checkCoverage=true :=
  cornerCoverage13389
set_option maxRecDepth 20000 in
theorem coverRun13390 : (List.range' 13390 2).all checkCoverage=true := indexed_coverage_range 13390 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar24_5 (a : Nat) (lo : 13374≤a) (hi : a<13392) : checkCoverage a=true := by
  by_cases s13383 : a<13383
  ·
    by_cases s13378 : a<13378
    ·
      by_cases s13375 : a<13375
      ·
        exact List.all_eq_true.mp coverRun13374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13377 : a<13377
        ·
          exact List.all_eq_true.mp coverRun13375 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13377 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13380 : a<13380
      ·
        exact List.all_eq_true.mp coverRun13378 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13381 : a<13381
        ·
          exact List.all_eq_true.mp coverRun13380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13381 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13387 : a<13387
    ·
      by_cases s13384 : a<13384
      ·
        exact List.all_eq_true.mp coverRun13383 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13386 : a<13386
        ·
          exact List.all_eq_true.mp coverRun13384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13386 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13389 : a<13389
      ·
        exact List.all_eq_true.mp coverRun13387 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13390 : a<13390
        ·
          exact List.all_eq_true.mp coverRun13389 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13390 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
