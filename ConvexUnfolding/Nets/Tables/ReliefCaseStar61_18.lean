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
private theorem partners33331_11242 : (List.range' 11242 6).all (neighborCheck 33331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33331_11248 : (List.range' 11248 5).all (neighborCheck 33331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33331_11253 : (List.range' 11253 2).all (neighborCheck 33331)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33331 : (List.range' 33331 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33331 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 6 7
    partners33331_11242
    (checked_append 11248 5 2 partners33331_11248 partners33331_11253)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33332 : (List.range' 33332 1).all checkCoverage=true := indexed_coverage_range 33332 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33331 : (List.range' 33331 2).all checkCoverage=true :=
  (checked_append 33331 1 1 cornerCoverage33331 cornerBlock33332)
set_option maxRecDepth 20000 in
private theorem partners33333_11297 : (List.range' 11297 5).all (neighborCheck 33333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33333_11302 : (List.range' 11302 5).all (neighborCheck 33333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33333_11307 : (List.range' 11307 6).all (neighborCheck 33333)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33333 : (List.range' 33333 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33333 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 5 11
    partners33333_11297
    (checked_append 11302 5 6 partners33333_11302 partners33333_11307)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33334 : (List.range' 33334 2).all checkCoverage=true := indexed_coverage_range 33334 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33333 : (List.range' 33333 3).all checkCoverage=true :=
  (checked_append 33333 1 2 cornerCoverage33333 cornerBlock33334)
set_option maxRecDepth 20000 in
private theorem partners33336_11297 : (List.range' 11297 5).all (neighborCheck 33336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33336_11302 : (List.range' 11302 5).all (neighborCheck 33336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33336_11307 : (List.range' 11307 6).all (neighborCheck 33336)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33336 : (List.range' 33336 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33336 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 5 11
    partners33336_11297
    (checked_append 11302 5 6 partners33336_11302 partners33336_11307)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33337 : (List.range' 33337 2).all checkCoverage=true := indexed_coverage_range 33337 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33336 : (List.range' 33336 3).all checkCoverage=true :=
  (checked_append 33336 1 2 cornerCoverage33336 cornerBlock33337)
set_option maxRecDepth 20000 in
private theorem partners33339_11297 : (List.range' 11297 5).all (neighborCheck 33339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33339_11302 : (List.range' 11302 5).all (neighborCheck 33339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33339_11307 : (List.range' 11307 6).all (neighborCheck 33339)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33339 : (List.range' 33339 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33339 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 5 11
    partners33339_11297
    (checked_append 11302 5 6 partners33339_11302 partners33339_11307)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33340 : (List.range' 33340 2).all checkCoverage=true := indexed_coverage_range 33340 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33339 : (List.range' 33339 3).all checkCoverage=true :=
  (checked_append 33339 1 2 cornerCoverage33339 cornerBlock33340)
set_option maxRecDepth 20000 in
private theorem partners33342_11297 : (List.range' 11297 5).all (neighborCheck 33342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33342_11302 : (List.range' 11302 5).all (neighborCheck 33342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33342_11307 : (List.range' 11307 6).all (neighborCheck 33342)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33342 : (List.range' 33342 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33342 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 5 11
    partners33342_11297
    (checked_append 11302 5 6 partners33342_11302 partners33342_11307)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33343 : (List.range' 33343 2).all checkCoverage=true := indexed_coverage_range 33343 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33342 : (List.range' 33342 3).all checkCoverage=true :=
  (checked_append 33342 1 2 cornerCoverage33342 cornerBlock33343)
set_option maxRecDepth 20000 in
private theorem partners33345_11297 : (List.range' 11297 5).all (neighborCheck 33345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33345_11302 : (List.range' 11302 5).all (neighborCheck 33345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33345_11307 : (List.range' 11307 6).all (neighborCheck 33345)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33345 : (List.range' 33345 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33345 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 5 11
    partners33345_11297
    (checked_append 11302 5 6 partners33345_11302 partners33345_11307)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33346 : (List.range' 33346 2).all checkCoverage=true := indexed_coverage_range 33346 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33345 : (List.range' 33345 3).all checkCoverage=true :=
  (checked_append 33345 1 2 cornerCoverage33345 cornerBlock33346)
set_option maxRecDepth 20000 in
private theorem partners33348_11053 : (List.range' 11053 6).all (neighborCheck 33348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33348_11059 : (List.range' 11059 5).all (neighborCheck 33348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33348_11064 : (List.range' 11064 1).all (neighborCheck 33348)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33348 : (List.range' 33348 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33348 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 6 6
    partners33348_11053
    (checked_append 11059 5 1 partners33348_11059 partners33348_11064)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33349 : (List.range' 33349 2).all checkCoverage=true := indexed_coverage_range 33349 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33348 : (List.range' 33348 3).all checkCoverage=true :=
  (checked_append 33348 1 2 cornerCoverage33348 cornerBlock33349)
set_option maxRecDepth 20000 in
private theorem partners33351_11053 : (List.range' 11053 5).all (neighborCheck 33351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33351_11058 : (List.range' 11058 6).all (neighborCheck 33351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33351_11064 : (List.range' 11064 1).all (neighborCheck 33351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33351 : (List.range' 33351 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33351 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 5 7
    partners33351_11053
    (checked_append 11058 6 1 partners33351_11058 partners33351_11064)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33352 : (List.range' 33352 2).all checkCoverage=true := indexed_coverage_range 33352 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33351 : (List.range' 33351 3).all checkCoverage=true :=
  (checked_append 33351 1 2 cornerCoverage33351 cornerBlock33352)
set_option maxRecDepth 20000 in
private theorem partners33354_11053 : (List.range' 11053 5).all (neighborCheck 33354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33354_11058 : (List.range' 11058 6).all (neighborCheck 33354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33354_11064 : (List.range' 11064 1).all (neighborCheck 33354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33354 : (List.range' 33354 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33354 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 5 7
    partners33354_11053
    (checked_append 11058 6 1 partners33354_11058 partners33354_11064)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33355 : (List.range' 33355 2).all checkCoverage=true := indexed_coverage_range 33355 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33354 : (List.range' 33354 3).all checkCoverage=true :=
  (checked_append 33354 1 2 cornerCoverage33354 cornerBlock33355)
set_option maxRecDepth 20000 in
private theorem partners33357_11053 : (List.range' 11053 5).all (neighborCheck 33357)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33357_11058 : (List.range' 11058 6).all (neighborCheck 33357)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33357_11064 : (List.range' 11064 1).all (neighborCheck 33357)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33357 : (List.range' 33357 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33357 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 5 7
    partners33357_11053
    (checked_append 11058 6 1 partners33357_11058 partners33357_11064)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33358 : (List.range' 33358 2).all checkCoverage=true := indexed_coverage_range 33358 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33360_11053 : (List.range' 11053 5).all (neighborCheck 33360)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33360_11058 : (List.range' 11058 6).all (neighborCheck 33360)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33360_11064 : (List.range' 11064 1).all (neighborCheck 33360)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33360 : (List.range' 33360 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33360 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 5 7
    partners33360_11053
    (checked_append 11058 6 1 partners33360_11058 partners33360_11064)))

theorem coverRun33357 : (List.range' 33357 4).all checkCoverage=true :=
  (checked_append 33357 1 3
    cornerCoverage33357
    (checked_append 33358 2 1 cornerBlock33358 cornerCoverage33360))
set_option maxRecDepth 20000 in
private theorem cornerBlock33361 : (List.range' 33361 2).all checkCoverage=true := indexed_coverage_range 33361 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33363_11053 : (List.range' 11053 5).all (neighborCheck 33363)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33363_11058 : (List.range' 11058 6).all (neighborCheck 33363)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33363_11064 : (List.range' 11064 1).all (neighborCheck 33363)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33363 : (List.range' 33363 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33363 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 5 7
    partners33363_11053
    (checked_append 11058 6 1 partners33363_11058 partners33363_11064)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33364 : (List.range' 33364 2).all checkCoverage=true := indexed_coverage_range 33364 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33361 : (List.range' 33361 5).all checkCoverage=true :=
  (checked_append 33361 2 3
    cornerBlock33361
    (checked_append 33363 1 2 cornerCoverage33363 cornerBlock33364))
set_option maxRecDepth 20000 in
private theorem partners33366_11053 : (List.range' 11053 5).all (neighborCheck 33366)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33366_11058 : (List.range' 11058 5).all (neighborCheck 33366)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33366_11063 : (List.range' 11063 2).all (neighborCheck 33366)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33366 : (List.range' 33366 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33366 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 5 7
    partners33366_11053
    (checked_append 11058 5 2 partners33366_11058 partners33366_11063)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33367 : (List.range' 33367 4).all checkCoverage=true := indexed_coverage_range 33367 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33366 : (List.range' 33366 5).all checkCoverage=true :=
  (checked_append 33366 1 4 cornerCoverage33366 cornerBlock33367)
set_option maxRecDepth 20000 in
theorem coverRun33371 : (List.range' 33371 4).all checkCoverage=true := indexed_coverage_range 33371 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33375_10847 : (List.range' 10847 6).all (neighborCheck 33375)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33375_10853 : (List.range' 10853 5).all (neighborCheck 33375)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33375_10858 : (List.range' 10858 5).all (neighborCheck 33375)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33375_10863 : (List.range' 10863 2).all (neighborCheck 33375)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33375 : (List.range' 33375 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33375 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 6 5 partners33375_10847 partners33375_10853)
    (checked_append 10858 5 2 partners33375_10858 partners33375_10863)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33376 : (List.range' 33376 1).all checkCoverage=true := indexed_coverage_range 33376 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33375 : (List.range' 33375 2).all checkCoverage=true :=
  (checked_append 33375 1 1 cornerCoverage33375 cornerBlock33376)
set_option maxRecDepth 20000 in
private theorem cornerBlock33377 : (List.range' 33377 1).all checkCoverage=true := indexed_coverage_range 33377 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33378_10847 : (List.range' 10847 6).all (neighborCheck 33378)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33378_10853 : (List.range' 10853 5).all (neighborCheck 33378)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33378_10858 : (List.range' 10858 5).all (neighborCheck 33378)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33378_10863 : (List.range' 10863 2).all (neighborCheck 33378)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33378 : (List.range' 33378 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33378 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 6 5 partners33378_10847 partners33378_10853)
    (checked_append 10858 5 2 partners33378_10858 partners33378_10863)))

theorem coverRun33377 : (List.range' 33377 2).all checkCoverage=true :=
  (checked_append 33377 1 1 cornerBlock33377 cornerCoverage33378)
theorem coverageStar61_18 (a : Nat) (lo : 33331≤a) (hi : a<33379) : checkCoverage a=true := by
  by_cases s33351 : a<33351
  ·
    by_cases s33339 : a<33339
    ·
      by_cases s33333 : a<33333
      ·
        exact List.all_eq_true.mp coverRun33331 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33336 : a<33336
        ·
          exact List.all_eq_true.mp coverRun33333 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33345 : a<33345
      ·
        by_cases s33342 : a<33342
        ·
          exact List.all_eq_true.mp coverRun33339 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33342 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33348 : a<33348
        ·
          exact List.all_eq_true.mp coverRun33345 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33348 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33366 : a<33366
    ·
      by_cases s33357 : a<33357
      ·
        by_cases s33354 : a<33354
        ·
          exact List.all_eq_true.mp coverRun33351 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33354 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33361 : a<33361
        ·
          exact List.all_eq_true.mp coverRun33357 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33361 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33375 : a<33375
      ·
        by_cases s33371 : a<33371
        ·
          exact List.all_eq_true.mp coverRun33366 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33371 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33377 : a<33377
        ·
          exact List.all_eq_true.mp coverRun33375 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33377 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
