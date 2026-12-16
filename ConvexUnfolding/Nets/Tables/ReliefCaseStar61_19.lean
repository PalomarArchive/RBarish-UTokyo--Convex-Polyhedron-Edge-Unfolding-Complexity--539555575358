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
private theorem cornerBlock33379 : (List.range' 33379 2).all checkCoverage=true := indexed_coverage_range 33379 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33381_10847 : (List.range' 10847 5).all (neighborCheck 33381)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33381_10852 : (List.range' 10852 6).all (neighborCheck 33381)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33381_10858 : (List.range' 10858 5).all (neighborCheck 33381)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33381_10863 : (List.range' 10863 2).all (neighborCheck 33381)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33381 : (List.range' 33381 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33381 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 5 6 partners33381_10847 partners33381_10852)
    (checked_append 10858 5 2 partners33381_10858 partners33381_10863)))

theorem coverRun33379 : (List.range' 33379 3).all checkCoverage=true :=
  (checked_append 33379 2 1 cornerBlock33379 cornerCoverage33381)
set_option maxRecDepth 20000 in
private theorem cornerBlock33382 : (List.range' 33382 2).all checkCoverage=true := indexed_coverage_range 33382 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33384_10847 : (List.range' 10847 5).all (neighborCheck 33384)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33384_10852 : (List.range' 10852 6).all (neighborCheck 33384)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33384_10858 : (List.range' 10858 5).all (neighborCheck 33384)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33384_10863 : (List.range' 10863 2).all (neighborCheck 33384)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33384 : (List.range' 33384 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33384 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 5 6 partners33384_10847 partners33384_10852)
    (checked_append 10858 5 2 partners33384_10858 partners33384_10863)))

theorem coverRun33382 : (List.range' 33382 3).all checkCoverage=true :=
  (checked_append 33382 2 1 cornerBlock33382 cornerCoverage33384)
set_option maxRecDepth 20000 in
private theorem cornerBlock33385 : (List.range' 33385 2).all checkCoverage=true := indexed_coverage_range 33385 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33387_10847 : (List.range' 10847 5).all (neighborCheck 33387)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33387_10852 : (List.range' 10852 6).all (neighborCheck 33387)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33387_10858 : (List.range' 10858 5).all (neighborCheck 33387)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33387_10863 : (List.range' 10863 2).all (neighborCheck 33387)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33387 : (List.range' 33387 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33387 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 5 6 partners33387_10847 partners33387_10852)
    (checked_append 10858 5 2 partners33387_10858 partners33387_10863)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33388 : (List.range' 33388 1).all checkCoverage=true := indexed_coverage_range 33388 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33385 : (List.range' 33385 4).all checkCoverage=true :=
  (checked_append 33385 2 2
    cornerBlock33385
    (checked_append 33387 1 1 cornerCoverage33387 cornerBlock33388))
set_option maxRecDepth 20000 in
private theorem cornerBlock33389 : (List.range' 33389 1).all checkCoverage=true := indexed_coverage_range 33389 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33390_10847 : (List.range' 10847 5).all (neighborCheck 33390)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33390_10852 : (List.range' 10852 6).all (neighborCheck 33390)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33390_10858 : (List.range' 10858 5).all (neighborCheck 33390)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33390_10863 : (List.range' 10863 2).all (neighborCheck 33390)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33390 : (List.range' 33390 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33390 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 5 6 partners33390_10847 partners33390_10852)
    (checked_append 10858 5 2 partners33390_10858 partners33390_10863)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33391 : (List.range' 33391 2).all checkCoverage=true := indexed_coverage_range 33391 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33389 : (List.range' 33389 4).all checkCoverage=true :=
  (checked_append 33389 1 3
    cornerBlock33389
    (checked_append 33390 1 2 cornerCoverage33390 cornerBlock33391))
set_option maxRecDepth 20000 in
private theorem partners33393_10847 : (List.range' 10847 5).all (neighborCheck 33393)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33393_10852 : (List.range' 10852 6).all (neighborCheck 33393)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33393_10858 : (List.range' 10858 5).all (neighborCheck 33393)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33393_10863 : (List.range' 10863 2).all (neighborCheck 33393)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33393 : (List.range' 33393 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33393 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 5 6 partners33393_10847 partners33393_10852)
    (checked_append 10858 5 2 partners33393_10858 partners33393_10863)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33394 : (List.range' 33394 2).all checkCoverage=true := indexed_coverage_range 33394 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33393 : (List.range' 33393 3).all checkCoverage=true :=
  (checked_append 33393 1 2 cornerCoverage33393 cornerBlock33394)
set_option maxRecDepth 20000 in
private theorem partners33396_10847 : (List.range' 10847 5).all (neighborCheck 33396)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33396_10852 : (List.range' 10852 5).all (neighborCheck 33396)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33396_10857 : (List.range' 10857 6).all (neighborCheck 33396)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33396_10863 : (List.range' 10863 2).all (neighborCheck 33396)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33396 : (List.range' 33396 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33396 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 10 8
    (checked_append 10847 5 5 partners33396_10847 partners33396_10852)
    (checked_append 10857 6 2 partners33396_10857 partners33396_10863)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33397 : (List.range' 33397 1).all checkCoverage=true := indexed_coverage_range 33397 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33396 : (List.range' 33396 2).all checkCoverage=true :=
  (checked_append 33396 1 1 cornerCoverage33396 cornerBlock33397)
set_option maxRecDepth 20000 in
private theorem cornerBlock33398 : (List.range' 33398 1).all checkCoverage=true := indexed_coverage_range 33398 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33399_10847 : (List.range' 10847 5).all (neighborCheck 33399)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33399_10852 : (List.range' 10852 5).all (neighborCheck 33399)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33399_10857 : (List.range' 10857 6).all (neighborCheck 33399)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33399_10863 : (List.range' 10863 2).all (neighborCheck 33399)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33399 : (List.range' 33399 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33399 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 10 8
    (checked_append 10847 5 5 partners33399_10847 partners33399_10852)
    (checked_append 10857 6 2 partners33399_10857 partners33399_10863)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33400 : (List.range' 33400 2).all checkCoverage=true := indexed_coverage_range 33400 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33398 : (List.range' 33398 4).all checkCoverage=true :=
  (checked_append 33398 1 3
    cornerBlock33398
    (checked_append 33399 1 2 cornerCoverage33399 cornerBlock33400))
set_option maxRecDepth 20000 in
private theorem partners33402_10847 : (List.range' 10847 5).all (neighborCheck 33402)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33402_10852 : (List.range' 10852 5).all (neighborCheck 33402)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33402_10857 : (List.range' 10857 6).all (neighborCheck 33402)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33402_10863 : (List.range' 10863 2).all (neighborCheck 33402)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33402 : (List.range' 33402 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33402 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 10 8
    (checked_append 10847 5 5 partners33402_10847 partners33402_10852)
    (checked_append 10857 6 2 partners33402_10857 partners33402_10863)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33403 : (List.range' 33403 2).all checkCoverage=true := indexed_coverage_range 33403 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33402 : (List.range' 33402 3).all checkCoverage=true :=
  (checked_append 33402 1 2 cornerCoverage33402 cornerBlock33403)
set_option maxRecDepth 20000 in
private theorem partners33405_10847 : (List.range' 10847 5).all (neighborCheck 33405)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33405_10852 : (List.range' 10852 5).all (neighborCheck 33405)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33405_10857 : (List.range' 10857 6).all (neighborCheck 33405)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33405_10863 : (List.range' 10863 2).all (neighborCheck 33405)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33405 : (List.range' 33405 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33405 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 10 8
    (checked_append 10847 5 5 partners33405_10847 partners33405_10852)
    (checked_append 10857 6 2 partners33405_10857 partners33405_10863)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33406 : (List.range' 33406 2).all checkCoverage=true := indexed_coverage_range 33406 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33405 : (List.range' 33405 3).all checkCoverage=true :=
  (checked_append 33405 1 2 cornerCoverage33405 cornerBlock33406)
set_option maxRecDepth 20000 in
private theorem partners33408_10847 : (List.range' 10847 5).all (neighborCheck 33408)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33408_10852 : (List.range' 10852 5).all (neighborCheck 33408)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33408_10857 : (List.range' 10857 6).all (neighborCheck 33408)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33408_10863 : (List.range' 10863 2).all (neighborCheck 33408)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33408 : (List.range' 33408 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33408 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 10 8
    (checked_append 10847 5 5 partners33408_10847 partners33408_10852)
    (checked_append 10857 6 2 partners33408_10857 partners33408_10863)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33409 : (List.range' 33409 2).all checkCoverage=true := indexed_coverage_range 33409 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33408 : (List.range' 33408 3).all checkCoverage=true :=
  (checked_append 33408 1 2 cornerCoverage33408 cornerBlock33409)
set_option maxRecDepth 20000 in
private theorem partners33411_10847 : (List.range' 10847 5).all (neighborCheck 33411)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33411_10852 : (List.range' 10852 5).all (neighborCheck 33411)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33411_10857 : (List.range' 10857 5).all (neighborCheck 33411)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33411_10862 : (List.range' 10862 3).all (neighborCheck 33411)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33411 : (List.range' 33411 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33411 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 10 8
    (checked_append 10847 5 5 partners33411_10847 partners33411_10852)
    (checked_append 10857 5 3 partners33411_10857 partners33411_10862)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33412 : (List.range' 33412 2).all checkCoverage=true := indexed_coverage_range 33412 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33411 : (List.range' 33411 3).all checkCoverage=true :=
  (checked_append 33411 1 2 cornerCoverage33411 cornerBlock33412)
set_option maxRecDepth 20000 in
private theorem partners33414_10847 : (List.range' 10847 5).all (neighborCheck 33414)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33414_10852 : (List.range' 10852 5).all (neighborCheck 33414)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33414_10857 : (List.range' 10857 5).all (neighborCheck 33414)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33414_10862 : (List.range' 10862 3).all (neighborCheck 33414)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33414 : (List.range' 33414 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33414 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 10 8
    (checked_append 10847 5 5 partners33414_10847 partners33414_10852)
    (checked_append 10857 5 3 partners33414_10857 partners33414_10862)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33415 : (List.range' 33415 2).all checkCoverage=true := indexed_coverage_range 33415 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33414 : (List.range' 33414 3).all checkCoverage=true :=
  (checked_append 33414 1 2 cornerCoverage33414 cornerBlock33415)
set_option maxRecDepth 20000 in
theorem coverRun33417 : (List.range' 33417 4).all checkCoverage=true := indexed_coverage_range 33417 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar61_19 (a : Nat) (lo : 33379≤a) (hi : a<33421) : checkCoverage a=true := by
  by_cases s33398 : a<33398
  ·
    by_cases s33389 : a<33389
    ·
      by_cases s33382 : a<33382
      ·
        exact List.all_eq_true.mp coverRun33379 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33385 : a<33385
        ·
          exact List.all_eq_true.mp coverRun33382 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33385 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33393 : a<33393
      ·
        exact List.all_eq_true.mp coverRun33389 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33396 : a<33396
        ·
          exact List.all_eq_true.mp coverRun33393 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33396 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33408 : a<33408
    ·
      by_cases s33402 : a<33402
      ·
        exact List.all_eq_true.mp coverRun33398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33405 : a<33405
        ·
          exact List.all_eq_true.mp coverRun33402 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33405 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33414 : a<33414
      ·
        by_cases s33411 : a<33411
        ·
          exact List.all_eq_true.mp coverRun33408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33411 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33417 : a<33417
        ·
          exact List.all_eq_true.mp coverRun33414 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33417 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
