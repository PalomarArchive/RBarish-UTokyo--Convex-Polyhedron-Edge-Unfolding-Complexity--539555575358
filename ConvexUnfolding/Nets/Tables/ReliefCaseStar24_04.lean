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
private theorem partners13356_17287 : (List.range' 17287 5).all (neighborCheck 13356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13356_17292 : (List.range' 17292 5).all (neighborCheck 13356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13356_17297 : (List.range' 17297 5).all (neighborCheck 13356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13356_17302 : (List.range' 17302 9).all (neighborCheck 13356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13356_17311 : (List.range' 17311 10).all (neighborCheck 13356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13356_17321 : (List.range' 17321 10).all (neighborCheck 13356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13356_17331 : (List.range' 17331 10).all (neighborCheck 13356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13356_17341 : (List.range' 17341 10).all (neighborCheck 13356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13356_17351 : (List.range' 17351 10).all (neighborCheck 13356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13356_17361 : (List.range' 17361 4).all (neighborCheck 13356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13356 : (List.range' 13356 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13356 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13356_17287 partners13356_17292)
      (checked_append 17297 5 19
        partners13356_17297
        (checked_append 17302 9 10 partners13356_17302 partners13356_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13356_17321 partners13356_17331)
      (checked_append 17341 10 14
        partners13356_17341
        (checked_append 17351 10 4 partners13356_17351 partners13356_17361)))))

theorem coverRun13356 : (List.range' 13356 1).all checkCoverage=true :=
  cornerCoverage13356
set_option maxRecDepth 20000 in
theorem coverRun13357 : (List.range' 13357 2).all checkCoverage=true := indexed_coverage_range 13357 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13359_17287 : (List.range' 17287 5).all (neighborCheck 13359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13359_17292 : (List.range' 17292 5).all (neighborCheck 13359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13359_17297 : (List.range' 17297 5).all (neighborCheck 13359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13359_17302 : (List.range' 17302 9).all (neighborCheck 13359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13359_17311 : (List.range' 17311 10).all (neighborCheck 13359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13359_17321 : (List.range' 17321 10).all (neighborCheck 13359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13359_17331 : (List.range' 17331 10).all (neighborCheck 13359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13359_17341 : (List.range' 17341 10).all (neighborCheck 13359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13359_17351 : (List.range' 17351 10).all (neighborCheck 13359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13359_17361 : (List.range' 17361 4).all (neighborCheck 13359)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13359 : (List.range' 13359 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13359 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13359_17287 partners13359_17292)
      (checked_append 17297 5 19
        partners13359_17297
        (checked_append 17302 9 10 partners13359_17302 partners13359_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13359_17321 partners13359_17331)
      (checked_append 17341 10 14
        partners13359_17341
        (checked_append 17351 10 4 partners13359_17351 partners13359_17361)))))

theorem coverRun13359 : (List.range' 13359 1).all checkCoverage=true :=
  cornerCoverage13359
set_option maxRecDepth 20000 in
theorem coverRun13360 : (List.range' 13360 2).all checkCoverage=true := indexed_coverage_range 13360 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13362_17287 : (List.range' 17287 5).all (neighborCheck 13362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13362_17292 : (List.range' 17292 5).all (neighborCheck 13362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13362_17297 : (List.range' 17297 5).all (neighborCheck 13362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13362_17302 : (List.range' 17302 9).all (neighborCheck 13362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13362_17311 : (List.range' 17311 10).all (neighborCheck 13362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13362_17321 : (List.range' 17321 10).all (neighborCheck 13362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13362_17331 : (List.range' 17331 10).all (neighborCheck 13362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13362_17341 : (List.range' 17341 10).all (neighborCheck 13362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13362_17351 : (List.range' 17351 10).all (neighborCheck 13362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13362_17361 : (List.range' 17361 4).all (neighborCheck 13362)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13362 : (List.range' 13362 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13362 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13362_17287 partners13362_17292)
      (checked_append 17297 5 19
        partners13362_17297
        (checked_append 17302 9 10 partners13362_17302 partners13362_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13362_17321 partners13362_17331)
      (checked_append 17341 10 14
        partners13362_17341
        (checked_append 17351 10 4 partners13362_17351 partners13362_17361)))))

theorem coverRun13362 : (List.range' 13362 1).all checkCoverage=true :=
  cornerCoverage13362
set_option maxRecDepth 20000 in
theorem coverRun13363 : (List.range' 13363 2).all checkCoverage=true := indexed_coverage_range 13363 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13365_17287 : (List.range' 17287 5).all (neighborCheck 13365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13365_17292 : (List.range' 17292 5).all (neighborCheck 13365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13365_17297 : (List.range' 17297 5).all (neighborCheck 13365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13365_17302 : (List.range' 17302 9).all (neighborCheck 13365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13365_17311 : (List.range' 17311 10).all (neighborCheck 13365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13365_17321 : (List.range' 17321 10).all (neighborCheck 13365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13365_17331 : (List.range' 17331 10).all (neighborCheck 13365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13365_17341 : (List.range' 17341 10).all (neighborCheck 13365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13365_17351 : (List.range' 17351 10).all (neighborCheck 13365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13365_17361 : (List.range' 17361 4).all (neighborCheck 13365)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13365 : (List.range' 13365 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13365 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13365_17287 partners13365_17292)
      (checked_append 17297 5 19
        partners13365_17297
        (checked_append 17302 9 10 partners13365_17302 partners13365_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13365_17321 partners13365_17331)
      (checked_append 17341 10 14
        partners13365_17341
        (checked_append 17351 10 4 partners13365_17351 partners13365_17361)))))

theorem coverRun13365 : (List.range' 13365 1).all checkCoverage=true :=
  cornerCoverage13365
set_option maxRecDepth 20000 in
theorem coverRun13366 : (List.range' 13366 2).all checkCoverage=true := indexed_coverage_range 13366 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13368_17287 : (List.range' 17287 5).all (neighborCheck 13368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13368_17292 : (List.range' 17292 5).all (neighborCheck 13368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13368_17297 : (List.range' 17297 5).all (neighborCheck 13368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13368_17302 : (List.range' 17302 9).all (neighborCheck 13368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13368_17311 : (List.range' 17311 10).all (neighborCheck 13368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13368_17321 : (List.range' 17321 10).all (neighborCheck 13368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13368_17331 : (List.range' 17331 10).all (neighborCheck 13368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13368_17341 : (List.range' 17341 10).all (neighborCheck 13368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13368_17351 : (List.range' 17351 10).all (neighborCheck 13368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13368_17361 : (List.range' 17361 4).all (neighborCheck 13368)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13368 : (List.range' 13368 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13368 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13368_17287 partners13368_17292)
      (checked_append 17297 5 19
        partners13368_17297
        (checked_append 17302 9 10 partners13368_17302 partners13368_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13368_17321 partners13368_17331)
      (checked_append 17341 10 14
        partners13368_17341
        (checked_append 17351 10 4 partners13368_17351 partners13368_17361)))))

theorem coverRun13368 : (List.range' 13368 1).all checkCoverage=true :=
  cornerCoverage13368
set_option maxRecDepth 20000 in
theorem coverRun13369 : (List.range' 13369 2).all checkCoverage=true := indexed_coverage_range 13369 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13371_17287 : (List.range' 17287 5).all (neighborCheck 13371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13371_17292 : (List.range' 17292 5).all (neighborCheck 13371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13371_17297 : (List.range' 17297 5).all (neighborCheck 13371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13371_17302 : (List.range' 17302 9).all (neighborCheck 13371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13371_17311 : (List.range' 17311 10).all (neighborCheck 13371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13371_17321 : (List.range' 17321 10).all (neighborCheck 13371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13371_17331 : (List.range' 17331 10).all (neighborCheck 13371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13371_17341 : (List.range' 17341 10).all (neighborCheck 13371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13371_17351 : (List.range' 17351 10).all (neighborCheck 13371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13371_17361 : (List.range' 17361 4).all (neighborCheck 13371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13371 : (List.range' 13371 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13371 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13371_17287 partners13371_17292)
      (checked_append 17297 5 19
        partners13371_17297
        (checked_append 17302 9 10 partners13371_17302 partners13371_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13371_17321 partners13371_17331)
      (checked_append 17341 10 14
        partners13371_17341
        (checked_append 17351 10 4 partners13371_17351 partners13371_17361)))))

theorem coverRun13371 : (List.range' 13371 1).all checkCoverage=true :=
  cornerCoverage13371
set_option maxRecDepth 20000 in
theorem coverRun13372 : (List.range' 13372 2).all checkCoverage=true := indexed_coverage_range 13372 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar24_4 (a : Nat) (lo : 13356≤a) (hi : a<13374) : checkCoverage a=true := by
  by_cases s13365 : a<13365
  ·
    by_cases s13360 : a<13360
    ·
      by_cases s13357 : a<13357
      ·
        exact List.all_eq_true.mp coverRun13356 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13359 : a<13359
        ·
          exact List.all_eq_true.mp coverRun13357 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13359 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13362 : a<13362
      ·
        exact List.all_eq_true.mp coverRun13360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13363 : a<13363
        ·
          exact List.all_eq_true.mp coverRun13362 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13363 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13369 : a<13369
    ·
      by_cases s13366 : a<13366
      ·
        exact List.all_eq_true.mp coverRun13365 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13368 : a<13368
        ·
          exact List.all_eq_true.mp coverRun13366 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13371 : a<13371
      ·
        exact List.all_eq_true.mp coverRun13369 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13372 : a<13372
        ·
          exact List.all_eq_true.mp coverRun13371 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13372 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
