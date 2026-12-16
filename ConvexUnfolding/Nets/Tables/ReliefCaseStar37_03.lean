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
private theorem partners20367_17365 : (List.range' 17365 5).all (neighborCheck 20367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20367_17370 : (List.range' 17370 10).all (neighborCheck 20367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20367_17380 : (List.range' 17380 10).all (neighborCheck 20367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20367_17390 : (List.range' 17390 10).all (neighborCheck 20367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20367_17400 : (List.range' 17400 10).all (neighborCheck 20367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20367_17410 : (List.range' 17410 10).all (neighborCheck 20367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20367_17420 : (List.range' 17420 10).all (neighborCheck 20367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20367_17430 : (List.range' 17430 10).all (neighborCheck 20367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20367_17440 : (List.range' 17440 10).all (neighborCheck 20367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20367_17450 : (List.range' 17450 10).all (neighborCheck 20367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20367 : (List.range' 20367 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20367 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20367_17365 partners20367_17370)
      (checked_append 17380 10 20
        partners20367_17380
        (checked_append 17390 10 10 partners20367_17390 partners20367_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20367_17410 partners20367_17420)
      (checked_append 17430 10 20
        partners20367_17430
        (checked_append 17440 10 10 partners20367_17440 partners20367_17450)))))

theorem coverRun20367 : (List.range' 20367 1).all checkCoverage=true :=
  cornerCoverage20367
set_option maxRecDepth 20000 in
theorem coverRun20368 : (List.range' 20368 2).all checkCoverage=true := indexed_coverage_range 20368 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20370_17365 : (List.range' 17365 5).all (neighborCheck 20370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20370_17370 : (List.range' 17370 10).all (neighborCheck 20370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20370_17380 : (List.range' 17380 10).all (neighborCheck 20370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20370_17390 : (List.range' 17390 10).all (neighborCheck 20370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20370_17400 : (List.range' 17400 10).all (neighborCheck 20370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20370_17410 : (List.range' 17410 10).all (neighborCheck 20370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20370_17420 : (List.range' 17420 10).all (neighborCheck 20370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20370_17430 : (List.range' 17430 10).all (neighborCheck 20370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20370_17440 : (List.range' 17440 10).all (neighborCheck 20370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20370_17450 : (List.range' 17450 10).all (neighborCheck 20370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20370 : (List.range' 20370 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20370 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20370_17365 partners20370_17370)
      (checked_append 17380 10 20
        partners20370_17380
        (checked_append 17390 10 10 partners20370_17390 partners20370_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20370_17410 partners20370_17420)
      (checked_append 17430 10 20
        partners20370_17430
        (checked_append 17440 10 10 partners20370_17440 partners20370_17450)))))

theorem coverRun20370 : (List.range' 20370 1).all checkCoverage=true :=
  cornerCoverage20370
set_option maxRecDepth 20000 in
theorem coverRun20371 : (List.range' 20371 2).all checkCoverage=true := indexed_coverage_range 20371 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20373_17365 : (List.range' 17365 5).all (neighborCheck 20373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20373_17370 : (List.range' 17370 10).all (neighborCheck 20373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20373_17380 : (List.range' 17380 10).all (neighborCheck 20373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20373_17390 : (List.range' 17390 10).all (neighborCheck 20373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20373_17400 : (List.range' 17400 10).all (neighborCheck 20373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20373_17410 : (List.range' 17410 10).all (neighborCheck 20373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20373_17420 : (List.range' 17420 10).all (neighborCheck 20373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20373_17430 : (List.range' 17430 10).all (neighborCheck 20373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20373_17440 : (List.range' 17440 10).all (neighborCheck 20373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20373_17450 : (List.range' 17450 10).all (neighborCheck 20373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20373 : (List.range' 20373 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20373 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20373_17365 partners20373_17370)
      (checked_append 17380 10 20
        partners20373_17380
        (checked_append 17390 10 10 partners20373_17390 partners20373_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20373_17410 partners20373_17420)
      (checked_append 17430 10 20
        partners20373_17430
        (checked_append 17440 10 10 partners20373_17440 partners20373_17450)))))

theorem coverRun20373 : (List.range' 20373 1).all checkCoverage=true :=
  cornerCoverage20373
set_option maxRecDepth 20000 in
theorem coverRun20374 : (List.range' 20374 2).all checkCoverage=true := indexed_coverage_range 20374 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20376_17365 : (List.range' 17365 5).all (neighborCheck 20376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20376_17370 : (List.range' 17370 10).all (neighborCheck 20376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20376_17380 : (List.range' 17380 10).all (neighborCheck 20376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20376_17390 : (List.range' 17390 10).all (neighborCheck 20376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20376_17400 : (List.range' 17400 10).all (neighborCheck 20376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20376_17410 : (List.range' 17410 10).all (neighborCheck 20376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20376_17420 : (List.range' 17420 10).all (neighborCheck 20376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20376_17430 : (List.range' 17430 10).all (neighborCheck 20376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20376_17440 : (List.range' 17440 10).all (neighborCheck 20376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20376_17450 : (List.range' 17450 10).all (neighborCheck 20376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20376 : (List.range' 20376 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20376 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20376_17365 partners20376_17370)
      (checked_append 17380 10 20
        partners20376_17380
        (checked_append 17390 10 10 partners20376_17390 partners20376_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20376_17410 partners20376_17420)
      (checked_append 17430 10 20
        partners20376_17430
        (checked_append 17440 10 10 partners20376_17440 partners20376_17450)))))

theorem coverRun20376 : (List.range' 20376 1).all checkCoverage=true :=
  cornerCoverage20376
set_option maxRecDepth 20000 in
theorem coverRun20377 : (List.range' 20377 2).all checkCoverage=true := indexed_coverage_range 20377 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20379_17365 : (List.range' 17365 5).all (neighborCheck 20379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20379_17370 : (List.range' 17370 10).all (neighborCheck 20379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20379_17380 : (List.range' 17380 10).all (neighborCheck 20379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20379_17390 : (List.range' 17390 10).all (neighborCheck 20379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20379_17400 : (List.range' 17400 10).all (neighborCheck 20379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20379_17410 : (List.range' 17410 10).all (neighborCheck 20379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20379_17420 : (List.range' 17420 10).all (neighborCheck 20379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20379_17430 : (List.range' 17430 10).all (neighborCheck 20379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20379_17440 : (List.range' 17440 10).all (neighborCheck 20379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20379_17450 : (List.range' 17450 10).all (neighborCheck 20379)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20379 : (List.range' 20379 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20379 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20379_17365 partners20379_17370)
      (checked_append 17380 10 20
        partners20379_17380
        (checked_append 17390 10 10 partners20379_17390 partners20379_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20379_17410 partners20379_17420)
      (checked_append 17430 10 20
        partners20379_17430
        (checked_append 17440 10 10 partners20379_17440 partners20379_17450)))))

theorem coverRun20379 : (List.range' 20379 1).all checkCoverage=true :=
  cornerCoverage20379
set_option maxRecDepth 20000 in
theorem coverRun20380 : (List.range' 20380 2).all checkCoverage=true := indexed_coverage_range 20380 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners20382_17365 : (List.range' 17365 5).all (neighborCheck 20382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20382_17370 : (List.range' 17370 10).all (neighborCheck 20382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20382_17380 : (List.range' 17380 10).all (neighborCheck 20382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20382_17390 : (List.range' 17390 10).all (neighborCheck 20382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20382_17400 : (List.range' 17400 10).all (neighborCheck 20382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20382_17410 : (List.range' 17410 10).all (neighborCheck 20382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20382_17420 : (List.range' 17420 10).all (neighborCheck 20382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20382_17430 : (List.range' 17430 10).all (neighborCheck 20382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20382_17440 : (List.range' 17440 10).all (neighborCheck 20382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners20382_17450 : (List.range' 17450 10).all (neighborCheck 20382)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage20382 : (List.range' 20382 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 20382 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 45 50
    (checked_append 17365 15 30
      (checked_append 17365 5 10 partners20382_17365 partners20382_17370)
      (checked_append 17380 10 20
        partners20382_17380
        (checked_append 17390 10 10 partners20382_17390 partners20382_17400)))
    (checked_append 17410 20 30
      (checked_append 17410 10 10 partners20382_17410 partners20382_17420)
      (checked_append 17430 10 20
        partners20382_17430
        (checked_append 17440 10 10 partners20382_17440 partners20382_17450)))))

theorem coverRun20382 : (List.range' 20382 1).all checkCoverage=true :=
  cornerCoverage20382
set_option maxRecDepth 20000 in
theorem coverRun20383 : (List.range' 20383 2).all checkCoverage=true := indexed_coverage_range 20383 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar37_3 (a : Nat) (lo : 20367≤a) (hi : a<20385) : checkCoverage a=true := by
  by_cases s20376 : a<20376
  ·
    by_cases s20371 : a<20371
    ·
      by_cases s20368 : a<20368
      ·
        exact List.all_eq_true.mp coverRun20367 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20370 : a<20370
        ·
          exact List.all_eq_true.mp coverRun20368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20373 : a<20373
      ·
        exact List.all_eq_true.mp coverRun20371 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20374 : a<20374
        ·
          exact List.all_eq_true.mp coverRun20373 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s20380 : a<20380
    ·
      by_cases s20377 : a<20377
      ·
        exact List.all_eq_true.mp coverRun20376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20379 : a<20379
        ·
          exact List.all_eq_true.mp coverRun20377 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20379 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20382 : a<20382
      ·
        exact List.all_eq_true.mp coverRun20380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20383 : a<20383
        ·
          exact List.all_eq_true.mp coverRun20382 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20383 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
