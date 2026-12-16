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
private theorem cornerBlock33299 : (List.range' 33299 1).all checkCoverage=true := indexed_coverage_range 33299 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33300_12827 : (List.range' 12827 5).all (neighborCheck 33300)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33300_12832 : (List.range' 12832 5).all (neighborCheck 33300)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33300_12837 : (List.range' 12837 5).all (neighborCheck 33300)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33300_12842 : (List.range' 12842 6).all (neighborCheck 33300)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33300_12848 : (List.range' 12848 1).all (neighborCheck 33300)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33300 : (List.range' 33300 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33300 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33300_12827 partners33300_12832)
    (checked_append 12837 5 7
      partners33300_12837
      (checked_append 12842 6 1 partners33300_12842 partners33300_12848))))

theorem coverRun33299 : (List.range' 33299 2).all checkCoverage=true :=
  (checked_append 33299 1 1 cornerBlock33299 cornerCoverage33300)
set_option maxRecDepth 20000 in
theorem coverRun33301 : (List.range' 33301 2).all checkCoverage=true := indexed_coverage_range 33301 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33303_12827 : (List.range' 12827 5).all (neighborCheck 33303)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33303_12832 : (List.range' 12832 5).all (neighborCheck 33303)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33303_12837 : (List.range' 12837 5).all (neighborCheck 33303)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33303_12842 : (List.range' 12842 6).all (neighborCheck 33303)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33303_12848 : (List.range' 12848 1).all (neighborCheck 33303)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33303 : (List.range' 33303 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33303 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33303_12827 partners33303_12832)
    (checked_append 12837 5 7
      partners33303_12837
      (checked_append 12842 6 1 partners33303_12842 partners33303_12848))))

set_option maxRecDepth 20000 in
private theorem cornerBlock33304 : (List.range' 33304 1).all checkCoverage=true := indexed_coverage_range 33304 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33303 : (List.range' 33303 2).all checkCoverage=true :=
  (checked_append 33303 1 1 cornerCoverage33303 cornerBlock33304)
set_option maxRecDepth 20000 in
private theorem cornerBlock33305 : (List.range' 33305 1).all checkCoverage=true := indexed_coverage_range 33305 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33306_12827 : (List.range' 12827 5).all (neighborCheck 33306)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33306_12832 : (List.range' 12832 5).all (neighborCheck 33306)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33306_12837 : (List.range' 12837 5).all (neighborCheck 33306)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33306_12842 : (List.range' 12842 6).all (neighborCheck 33306)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33306_12848 : (List.range' 12848 1).all (neighborCheck 33306)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33306 : (List.range' 33306 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33306 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33306_12827 partners33306_12832)
    (checked_append 12837 5 7
      partners33306_12837
      (checked_append 12842 6 1 partners33306_12842 partners33306_12848))))

theorem coverRun33305 : (List.range' 33305 2).all checkCoverage=true :=
  (checked_append 33305 1 1 cornerBlock33305 cornerCoverage33306)
set_option maxRecDepth 20000 in
theorem coverRun33307 : (List.range' 33307 2).all checkCoverage=true := indexed_coverage_range 33307 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33309_12827 : (List.range' 12827 5).all (neighborCheck 33309)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33309_12832 : (List.range' 12832 5).all (neighborCheck 33309)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33309_12837 : (List.range' 12837 5).all (neighborCheck 33309)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33309_12842 : (List.range' 12842 6).all (neighborCheck 33309)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33309_12848 : (List.range' 12848 1).all (neighborCheck 33309)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33309 : (List.range' 33309 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33309 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33309_12827 partners33309_12832)
    (checked_append 12837 5 7
      partners33309_12837
      (checked_append 12842 6 1 partners33309_12842 partners33309_12848))))

set_option maxRecDepth 20000 in
private theorem cornerBlock33310 : (List.range' 33310 1).all checkCoverage=true := indexed_coverage_range 33310 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33309 : (List.range' 33309 2).all checkCoverage=true :=
  (checked_append 33309 1 1 cornerCoverage33309 cornerBlock33310)
set_option maxRecDepth 20000 in
private theorem cornerBlock33311 : (List.range' 33311 1).all checkCoverage=true := indexed_coverage_range 33311 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33312_12827 : (List.range' 12827 5).all (neighborCheck 33312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33312_12832 : (List.range' 12832 5).all (neighborCheck 33312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33312_12837 : (List.range' 12837 5).all (neighborCheck 33312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33312_12842 : (List.range' 12842 5).all (neighborCheck 33312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33312_12847 : (List.range' 12847 2).all (neighborCheck 33312)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33312 : (List.range' 33312 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33312 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33312_12827 partners33312_12832)
    (checked_append 12837 5 7
      partners33312_12837
      (checked_append 12842 5 2 partners33312_12842 partners33312_12847))))

theorem coverRun33311 : (List.range' 33311 2).all checkCoverage=true :=
  (checked_append 33311 1 1 cornerBlock33311 cornerCoverage33312)
set_option maxRecDepth 20000 in
private theorem cornerBlock33313 : (List.range' 33313 2).all checkCoverage=true := indexed_coverage_range 33313 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33315_11297 : (List.range' 11297 6).all (neighborCheck 33315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33315_11303 : (List.range' 11303 5).all (neighborCheck 33315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33315_11308 : (List.range' 11308 5).all (neighborCheck 33315)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33315 : (List.range' 33315 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33315 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 6 10
    partners33315_11297
    (checked_append 11303 5 5 partners33315_11303 partners33315_11308)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33316 : (List.range' 33316 1).all checkCoverage=true := indexed_coverage_range 33316 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33313 : (List.range' 33313 4).all checkCoverage=true :=
  (checked_append 33313 2 2
    cornerBlock33313
    (checked_append 33315 1 1 cornerCoverage33315 cornerBlock33316))
set_option maxRecDepth 20000 in
private theorem partners33317_11053 : (List.range' 11053 6).all (neighborCheck 33317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33317_11059 : (List.range' 11059 5).all (neighborCheck 33317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33317_11064 : (List.range' 11064 1).all (neighborCheck 33317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33317 : (List.range' 33317 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33317 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 6 6
    partners33317_11053
    (checked_append 11059 5 1 partners33317_11059 partners33317_11064)))

set_option maxRecDepth 20000 in
private theorem partners33318_11297 : (List.range' 11297 5).all (neighborCheck 33318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33318_11302 : (List.range' 11302 6).all (neighborCheck 33318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33318_11308 : (List.range' 11308 5).all (neighborCheck 33318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33318 : (List.range' 33318 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33318 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 5 11
    partners33318_11297
    (checked_append 11302 6 5 partners33318_11302 partners33318_11308)))

theorem coverRun33317 : (List.range' 33317 2).all checkCoverage=true :=
  (checked_append 33317 1 1 cornerCoverage33317 cornerCoverage33318)
set_option maxRecDepth 20000 in
private theorem cornerBlock33319 : (List.range' 33319 1).all checkCoverage=true := indexed_coverage_range 33319 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33320_10358 : (List.range' 10358 6).all (neighborCheck 33320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33320_10364 : (List.range' 10364 5).all (neighborCheck 33320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33320_10369 : (List.range' 10369 5).all (neighborCheck 33320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33320_10374 : (List.range' 10374 5).all (neighborCheck 33320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33320 : (List.range' 33320 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33320 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 6 5 partners33320_10358 partners33320_10364)
    (checked_append 10369 5 5 partners33320_10369 partners33320_10374)))

theorem coverRun33319 : (List.range' 33319 2).all checkCoverage=true :=
  (checked_append 33319 1 1 cornerBlock33319 cornerCoverage33320)
set_option maxRecDepth 20000 in
private theorem partners33321_11297 : (List.range' 11297 5).all (neighborCheck 33321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33321_11302 : (List.range' 11302 6).all (neighborCheck 33321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33321_11308 : (List.range' 11308 5).all (neighborCheck 33321)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33321 : (List.range' 33321 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33321 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 5 11
    partners33321_11297
    (checked_append 11302 6 5 partners33321_11302 partners33321_11308)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33322 : (List.range' 33322 1).all checkCoverage=true := indexed_coverage_range 33322 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33321 : (List.range' 33321 2).all checkCoverage=true :=
  (checked_append 33321 1 1 cornerCoverage33321 cornerBlock33322)
set_option maxRecDepth 20000 in
private theorem partners33323_11242 : (List.range' 11242 6).all (neighborCheck 33323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33323_11248 : (List.range' 11248 5).all (neighborCheck 33323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33323_11253 : (List.range' 11253 2).all (neighborCheck 33323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33323 : (List.range' 33323 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33323 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 6 7
    partners33323_11242
    (checked_append 11248 5 2 partners33323_11248 partners33323_11253)))

set_option maxRecDepth 20000 in
private theorem partners33324_11297 : (List.range' 11297 5).all (neighborCheck 33324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33324_11302 : (List.range' 11302 6).all (neighborCheck 33324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33324_11308 : (List.range' 11308 5).all (neighborCheck 33324)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33324 : (List.range' 33324 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33324 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 5 11
    partners33324_11297
    (checked_append 11302 6 5 partners33324_11302 partners33324_11308)))

theorem coverRun33323 : (List.range' 33323 2).all checkCoverage=true :=
  (checked_append 33323 1 1 cornerCoverage33323 cornerCoverage33324)
set_option maxRecDepth 20000 in
private theorem cornerBlock33325 : (List.range' 33325 2).all checkCoverage=true := indexed_coverage_range 33325 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33327_11297 : (List.range' 11297 5).all (neighborCheck 33327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33327_11302 : (List.range' 11302 6).all (neighborCheck 33327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33327_11308 : (List.range' 11308 5).all (neighborCheck 33327)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33327 : (List.range' 33327 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33327 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 5 11
    partners33327_11297
    (checked_append 11302 6 5 partners33327_11302 partners33327_11308)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33328 : (List.range' 33328 1).all checkCoverage=true := indexed_coverage_range 33328 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33325 : (List.range' 33325 4).all checkCoverage=true :=
  (checked_append 33325 2 2
    cornerBlock33325
    (checked_append 33327 1 1 cornerCoverage33327 cornerBlock33328))
set_option maxRecDepth 20000 in
private theorem cornerBlock33329 : (List.range' 33329 1).all checkCoverage=true := indexed_coverage_range 33329 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33330_11297 : (List.range' 11297 5).all (neighborCheck 33330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33330_11302 : (List.range' 11302 6).all (neighborCheck 33330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33330_11308 : (List.range' 11308 5).all (neighborCheck 33330)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33330 : (List.range' 33330 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33330 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 5 11
    partners33330_11297
    (checked_append 11302 6 5 partners33330_11302 partners33330_11308)))

theorem coverRun33329 : (List.range' 33329 2).all checkCoverage=true :=
  (checked_append 33329 1 1 cornerBlock33329 cornerCoverage33330)
theorem coverageStar61_17 (a : Nat) (lo : 33299≤a) (hi : a<33331) : checkCoverage a=true := by
  by_cases s33313 : a<33313
  ·
    by_cases s33305 : a<33305
    ·
      by_cases s33301 : a<33301
      ·
        exact List.all_eq_true.mp coverRun33299 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33303 : a<33303
        ·
          exact List.all_eq_true.mp coverRun33301 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33303 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33309 : a<33309
      ·
        by_cases s33307 : a<33307
        ·
          exact List.all_eq_true.mp coverRun33305 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33307 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33311 : a<33311
        ·
          exact List.all_eq_true.mp coverRun33309 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33311 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33321 : a<33321
    ·
      by_cases s33317 : a<33317
      ·
        exact List.all_eq_true.mp coverRun33313 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33319 : a<33319
        ·
          exact List.all_eq_true.mp coverRun33317 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33319 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33325 : a<33325
      ·
        by_cases s33323 : a<33323
        ·
          exact List.all_eq_true.mp coverRun33321 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33323 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33329 : a<33329
        ·
          exact List.all_eq_true.mp coverRun33325 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33329 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
