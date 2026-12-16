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
private theorem partners33275_10358 : (List.range' 10358 6).all (neighborCheck 33275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33275_10364 : (List.range' 10364 5).all (neighborCheck 33275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33275_10369 : (List.range' 10369 5).all (neighborCheck 33275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33275_10374 : (List.range' 10374 5).all (neighborCheck 33275)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33275 : (List.range' 33275 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33275 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 6 5 partners33275_10358 partners33275_10364)
    (checked_append 10369 5 5 partners33275_10369 partners33275_10374)))

theorem coverRun33275 : (List.range' 33275 1).all checkCoverage=true :=
  cornerCoverage33275
set_option maxRecDepth 20000 in
private theorem partners33276_12827 : (List.range' 12827 5).all (neighborCheck 33276)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33276_12832 : (List.range' 12832 6).all (neighborCheck 33276)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33276_12838 : (List.range' 12838 5).all (neighborCheck 33276)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33276_12843 : (List.range' 12843 5).all (neighborCheck 33276)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33276_12848 : (List.range' 12848 1).all (neighborCheck 33276)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33276 : (List.range' 33276 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33276 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 5 6 partners33276_12827 partners33276_12832)
    (checked_append 12838 5 6
      partners33276_12838
      (checked_append 12843 5 1 partners33276_12843 partners33276_12848))))

set_option maxRecDepth 20000 in
private theorem cornerBlock33277 : (List.range' 33277 1).all checkCoverage=true := indexed_coverage_range 33277 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33276 : (List.range' 33276 2).all checkCoverage=true :=
  (checked_append 33276 1 1 cornerCoverage33276 cornerBlock33277)
set_option maxRecDepth 20000 in
private theorem cornerBlock33278 : (List.range' 33278 1).all checkCoverage=true := indexed_coverage_range 33278 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33279_12827 : (List.range' 12827 5).all (neighborCheck 33279)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33279_12832 : (List.range' 12832 6).all (neighborCheck 33279)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33279_12838 : (List.range' 12838 5).all (neighborCheck 33279)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33279_12843 : (List.range' 12843 5).all (neighborCheck 33279)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33279_12848 : (List.range' 12848 1).all (neighborCheck 33279)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33279 : (List.range' 33279 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33279 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 5 6 partners33279_12827 partners33279_12832)
    (checked_append 12838 5 6
      partners33279_12838
      (checked_append 12843 5 1 partners33279_12843 partners33279_12848))))

theorem coverRun33278 : (List.range' 33278 2).all checkCoverage=true :=
  (checked_append 33278 1 1 cornerBlock33278 cornerCoverage33279)
set_option maxRecDepth 20000 in
private theorem partners33280_11619 : (List.range' 11619 6).all (neighborCheck 33280)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33280_11625 : (List.range' 11625 5).all (neighborCheck 33280)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33280_11630 : (List.range' 11630 5).all (neighborCheck 33280)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33280_11635 : (List.range' 11635 2).all (neighborCheck 33280)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33280 : (List.range' 33280 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33280 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 6 5 partners33280_11619 partners33280_11625)
    (checked_append 11630 5 2 partners33280_11630 partners33280_11635)))

theorem coverRun33280 : (List.range' 33280 1).all checkCoverage=true :=
  cornerCoverage33280
set_option maxRecDepth 20000 in
private theorem partners33281_11242 : (List.range' 11242 6).all (neighborCheck 33281)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33281_11248 : (List.range' 11248 5).all (neighborCheck 33281)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33281_11253 : (List.range' 11253 2).all (neighborCheck 33281)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33281 : (List.range' 33281 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33281 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 6 7
    partners33281_11242
    (checked_append 11248 5 2 partners33281_11248 partners33281_11253)))

theorem coverRun33281 : (List.range' 33281 1).all checkCoverage=true :=
  cornerCoverage33281
set_option maxRecDepth 20000 in
private theorem partners33282_12827 : (List.range' 12827 5).all (neighborCheck 33282)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33282_12832 : (List.range' 12832 5).all (neighborCheck 33282)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33282_12837 : (List.range' 12837 6).all (neighborCheck 33282)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33282_12843 : (List.range' 12843 5).all (neighborCheck 33282)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33282_12848 : (List.range' 12848 1).all (neighborCheck 33282)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33282 : (List.range' 33282 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33282 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33282_12827 partners33282_12832)
    (checked_append 12837 6 6
      partners33282_12837
      (checked_append 12843 5 1 partners33282_12843 partners33282_12848))))

theorem coverRun33282 : (List.range' 33282 1).all checkCoverage=true :=
  cornerCoverage33282
set_option maxRecDepth 20000 in
private theorem partners33283_11242 : (List.range' 11242 6).all (neighborCheck 33283)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33283_11248 : (List.range' 11248 5).all (neighborCheck 33283)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33283_11253 : (List.range' 11253 2).all (neighborCheck 33283)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33283 : (List.range' 33283 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33283 11242 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11242 6 7
    partners33283_11242
    (checked_append 11248 5 2 partners33283_11248 partners33283_11253)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33284 : (List.range' 33284 1).all checkCoverage=true := indexed_coverage_range 33284 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33283 : (List.range' 33283 2).all checkCoverage=true :=
  (checked_append 33283 1 1 cornerCoverage33283 cornerBlock33284)
set_option maxRecDepth 20000 in
private theorem partners33285_12827 : (List.range' 12827 5).all (neighborCheck 33285)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33285_12832 : (List.range' 12832 5).all (neighborCheck 33285)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33285_12837 : (List.range' 12837 6).all (neighborCheck 33285)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33285_12843 : (List.range' 12843 5).all (neighborCheck 33285)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33285_12848 : (List.range' 12848 1).all (neighborCheck 33285)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33285 : (List.range' 33285 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33285 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33285_12827 partners33285_12832)
    (checked_append 12837 6 6
      partners33285_12837
      (checked_append 12843 5 1 partners33285_12843 partners33285_12848))))

set_option maxRecDepth 20000 in
private theorem cornerBlock33286 : (List.range' 33286 1).all checkCoverage=true := indexed_coverage_range 33286 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33285 : (List.range' 33285 2).all checkCoverage=true :=
  (checked_append 33285 1 1 cornerCoverage33285 cornerBlock33286)
set_option maxRecDepth 20000 in
private theorem cornerBlock33287 : (List.range' 33287 1).all checkCoverage=true := indexed_coverage_range 33287 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33288_12827 : (List.range' 12827 5).all (neighborCheck 33288)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33288_12832 : (List.range' 12832 5).all (neighborCheck 33288)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33288_12837 : (List.range' 12837 6).all (neighborCheck 33288)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33288_12843 : (List.range' 12843 5).all (neighborCheck 33288)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33288_12848 : (List.range' 12848 1).all (neighborCheck 33288)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33288 : (List.range' 33288 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33288 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33288_12827 partners33288_12832)
    (checked_append 12837 6 6
      partners33288_12837
      (checked_append 12843 5 1 partners33288_12843 partners33288_12848))))

theorem coverRun33287 : (List.range' 33287 2).all checkCoverage=true :=
  (checked_append 33287 1 1 cornerBlock33287 cornerCoverage33288)
set_option maxRecDepth 20000 in
private theorem cornerBlock33289 : (List.range' 33289 1).all checkCoverage=true := indexed_coverage_range 33289 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33290_11619 : (List.range' 11619 6).all (neighborCheck 33290)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33290_11625 : (List.range' 11625 5).all (neighborCheck 33290)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33290_11630 : (List.range' 11630 5).all (neighborCheck 33290)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33290_11635 : (List.range' 11635 2).all (neighborCheck 33290)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33290 : (List.range' 33290 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33290 11619 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11619 11 7
    (checked_append 11619 6 5 partners33290_11619 partners33290_11625)
    (checked_append 11630 5 2 partners33290_11630 partners33290_11635)))

theorem coverRun33289 : (List.range' 33289 2).all checkCoverage=true :=
  (checked_append 33289 1 1 cornerBlock33289 cornerCoverage33290)
set_option maxRecDepth 20000 in
private theorem partners33291_12827 : (List.range' 12827 5).all (neighborCheck 33291)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33291_12832 : (List.range' 12832 5).all (neighborCheck 33291)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33291_12837 : (List.range' 12837 6).all (neighborCheck 33291)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33291_12843 : (List.range' 12843 5).all (neighborCheck 33291)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33291_12848 : (List.range' 12848 1).all (neighborCheck 33291)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33291 : (List.range' 33291 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33291 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33291_12827 partners33291_12832)
    (checked_append 12837 6 6
      partners33291_12837
      (checked_append 12843 5 1 partners33291_12843 partners33291_12848))))

theorem coverRun33291 : (List.range' 33291 1).all checkCoverage=true :=
  cornerCoverage33291
set_option maxRecDepth 20000 in
private theorem partners33292_10358 : (List.range' 10358 6).all (neighborCheck 33292)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33292_10364 : (List.range' 10364 5).all (neighborCheck 33292)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33292_10369 : (List.range' 10369 5).all (neighborCheck 33292)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33292_10374 : (List.range' 10374 5).all (neighborCheck 33292)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33292 : (List.range' 33292 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33292 10358 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10358 11 10
    (checked_append 10358 6 5 partners33292_10358 partners33292_10364)
    (checked_append 10369 5 5 partners33292_10369 partners33292_10374)))

theorem coverRun33292 : (List.range' 33292 1).all checkCoverage=true :=
  cornerCoverage33292
set_option maxRecDepth 20000 in
theorem coverRun33293 : (List.range' 33293 1).all checkCoverage=true := indexed_coverage_range 33293 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33294_12827 : (List.range' 12827 5).all (neighborCheck 33294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33294_12832 : (List.range' 12832 5).all (neighborCheck 33294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33294_12837 : (List.range' 12837 6).all (neighborCheck 33294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33294_12843 : (List.range' 12843 5).all (neighborCheck 33294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33294_12848 : (List.range' 12848 1).all (neighborCheck 33294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33294 : (List.range' 33294 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33294 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33294_12827 partners33294_12832)
    (checked_append 12837 6 6
      partners33294_12837
      (checked_append 12843 5 1 partners33294_12843 partners33294_12848))))

theorem coverRun33294 : (List.range' 33294 1).all checkCoverage=true :=
  cornerCoverage33294
set_option maxRecDepth 20000 in
theorem coverRun33295 : (List.range' 33295 2).all checkCoverage=true := indexed_coverage_range 33295 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33297_12827 : (List.range' 12827 5).all (neighborCheck 33297)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33297_12832 : (List.range' 12832 5).all (neighborCheck 33297)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33297_12837 : (List.range' 12837 5).all (neighborCheck 33297)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33297_12842 : (List.range' 12842 6).all (neighborCheck 33297)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33297_12848 : (List.range' 12848 1).all (neighborCheck 33297)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33297 : (List.range' 33297 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33297 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 10 12
    (checked_append 12827 5 5 partners33297_12827 partners33297_12832)
    (checked_append 12837 5 7
      partners33297_12837
      (checked_append 12842 6 1 partners33297_12842 partners33297_12848))))

set_option maxRecDepth 20000 in
private theorem cornerBlock33298 : (List.range' 33298 1).all checkCoverage=true := indexed_coverage_range 33298 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33297 : (List.range' 33297 2).all checkCoverage=true :=
  (checked_append 33297 1 1 cornerCoverage33297 cornerBlock33298)
theorem coverageStar61_16 (a : Nat) (lo : 33275≤a) (hi : a<33299) : checkCoverage a=true := by
  by_cases s33287 : a<33287
  ·
    by_cases s33281 : a<33281
    ·
      by_cases s33278 : a<33278
      ·
        by_cases s33276 : a<33276
        ·
          exact List.all_eq_true.mp coverRun33275 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33276 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33280 : a<33280
        ·
          exact List.all_eq_true.mp coverRun33278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33283 : a<33283
      ·
        by_cases s33282 : a<33282
        ·
          exact List.all_eq_true.mp coverRun33281 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33282 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33285 : a<33285
        ·
          exact List.all_eq_true.mp coverRun33283 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33285 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33293 : a<33293
    ·
      by_cases s33291 : a<33291
      ·
        by_cases s33289 : a<33289
        ·
          exact List.all_eq_true.mp coverRun33287 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33289 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33292 : a<33292
        ·
          exact List.all_eq_true.mp coverRun33291 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33292 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33295 : a<33295
      ·
        by_cases s33294 : a<33294
        ·
          exact List.all_eq_true.mp coverRun33293 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33294 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33297 : a<33297
        ·
          exact List.all_eq_true.mp coverRun33295 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33297 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
