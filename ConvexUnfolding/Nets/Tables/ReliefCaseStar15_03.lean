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
private theorem partners8361_17287 : (List.range' 17287 5).all (neighborCheck 8361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8361_17292 : (List.range' 17292 5).all (neighborCheck 8361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8361_17297 : (List.range' 17297 5).all (neighborCheck 8361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8361_17302 : (List.range' 17302 10).all (neighborCheck 8361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8361_17312 : (List.range' 17312 10).all (neighborCheck 8361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8361_17322 : (List.range' 17322 10).all (neighborCheck 8361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8361_17332 : (List.range' 17332 10).all (neighborCheck 8361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8361_17342 : (List.range' 17342 10).all (neighborCheck 8361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8361_17352 : (List.range' 17352 10).all (neighborCheck 8361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8361_17362 : (List.range' 17362 3).all (neighborCheck 8361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8361 : (List.range' 8361 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8361 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8361_17287 partners8361_17292)
      (checked_append 17297 5 20
        partners8361_17297
        (checked_append 17302 10 10 partners8361_17302 partners8361_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8361_17322 partners8361_17332)
      (checked_append 17342 10 13
        partners8361_17342
        (checked_append 17352 10 3 partners8361_17352 partners8361_17362)))))

theorem coverRun8361 : (List.range' 8361 1).all checkCoverage=true :=
  cornerCoverage8361
set_option maxRecDepth 20000 in
theorem coverRun8362 : (List.range' 8362 2).all checkCoverage=true := indexed_coverage_range 8362 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8364_17287 : (List.range' 17287 5).all (neighborCheck 8364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8364_17292 : (List.range' 17292 5).all (neighborCheck 8364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8364_17297 : (List.range' 17297 5).all (neighborCheck 8364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8364_17302 : (List.range' 17302 10).all (neighborCheck 8364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8364_17312 : (List.range' 17312 10).all (neighborCheck 8364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8364_17322 : (List.range' 17322 10).all (neighborCheck 8364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8364_17332 : (List.range' 17332 10).all (neighborCheck 8364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8364_17342 : (List.range' 17342 10).all (neighborCheck 8364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8364_17352 : (List.range' 17352 10).all (neighborCheck 8364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8364_17362 : (List.range' 17362 3).all (neighborCheck 8364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8364 : (List.range' 8364 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8364 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8364_17287 partners8364_17292)
      (checked_append 17297 5 20
        partners8364_17297
        (checked_append 17302 10 10 partners8364_17302 partners8364_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8364_17322 partners8364_17332)
      (checked_append 17342 10 13
        partners8364_17342
        (checked_append 17352 10 3 partners8364_17352 partners8364_17362)))))

theorem coverRun8364 : (List.range' 8364 1).all checkCoverage=true :=
  cornerCoverage8364
set_option maxRecDepth 20000 in
theorem coverRun8365 : (List.range' 8365 2).all checkCoverage=true := indexed_coverage_range 8365 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8367_17287 : (List.range' 17287 5).all (neighborCheck 8367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8367_17292 : (List.range' 17292 5).all (neighborCheck 8367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8367_17297 : (List.range' 17297 5).all (neighborCheck 8367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8367_17302 : (List.range' 17302 10).all (neighborCheck 8367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8367_17312 : (List.range' 17312 10).all (neighborCheck 8367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8367_17322 : (List.range' 17322 10).all (neighborCheck 8367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8367_17332 : (List.range' 17332 10).all (neighborCheck 8367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8367_17342 : (List.range' 17342 10).all (neighborCheck 8367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8367_17352 : (List.range' 17352 10).all (neighborCheck 8367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8367_17362 : (List.range' 17362 3).all (neighborCheck 8367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8367 : (List.range' 8367 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8367 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8367_17287 partners8367_17292)
      (checked_append 17297 5 20
        partners8367_17297
        (checked_append 17302 10 10 partners8367_17302 partners8367_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8367_17322 partners8367_17332)
      (checked_append 17342 10 13
        partners8367_17342
        (checked_append 17352 10 3 partners8367_17352 partners8367_17362)))))

theorem coverRun8367 : (List.range' 8367 1).all checkCoverage=true :=
  cornerCoverage8367
set_option maxRecDepth 20000 in
theorem coverRun8368 : (List.range' 8368 2).all checkCoverage=true := indexed_coverage_range 8368 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8370_17287 : (List.range' 17287 5).all (neighborCheck 8370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8370_17292 : (List.range' 17292 5).all (neighborCheck 8370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8370_17297 : (List.range' 17297 5).all (neighborCheck 8370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8370_17302 : (List.range' 17302 10).all (neighborCheck 8370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8370_17312 : (List.range' 17312 10).all (neighborCheck 8370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8370_17322 : (List.range' 17322 10).all (neighborCheck 8370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8370_17332 : (List.range' 17332 10).all (neighborCheck 8370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8370_17342 : (List.range' 17342 10).all (neighborCheck 8370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8370_17352 : (List.range' 17352 10).all (neighborCheck 8370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8370_17362 : (List.range' 17362 3).all (neighborCheck 8370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8370 : (List.range' 8370 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8370 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8370_17287 partners8370_17292)
      (checked_append 17297 5 20
        partners8370_17297
        (checked_append 17302 10 10 partners8370_17302 partners8370_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8370_17322 partners8370_17332)
      (checked_append 17342 10 13
        partners8370_17342
        (checked_append 17352 10 3 partners8370_17352 partners8370_17362)))))

theorem coverRun8370 : (List.range' 8370 1).all checkCoverage=true :=
  cornerCoverage8370
set_option maxRecDepth 20000 in
theorem coverRun8371 : (List.range' 8371 2).all checkCoverage=true := indexed_coverage_range 8371 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8373_17287 : (List.range' 17287 5).all (neighborCheck 8373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8373_17292 : (List.range' 17292 5).all (neighborCheck 8373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8373_17297 : (List.range' 17297 5).all (neighborCheck 8373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8373_17302 : (List.range' 17302 10).all (neighborCheck 8373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8373_17312 : (List.range' 17312 10).all (neighborCheck 8373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8373_17322 : (List.range' 17322 10).all (neighborCheck 8373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8373_17332 : (List.range' 17332 10).all (neighborCheck 8373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8373_17342 : (List.range' 17342 10).all (neighborCheck 8373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8373_17352 : (List.range' 17352 10).all (neighborCheck 8373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8373_17362 : (List.range' 17362 3).all (neighborCheck 8373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8373 : (List.range' 8373 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8373 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8373_17287 partners8373_17292)
      (checked_append 17297 5 20
        partners8373_17297
        (checked_append 17302 10 10 partners8373_17302 partners8373_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8373_17322 partners8373_17332)
      (checked_append 17342 10 13
        partners8373_17342
        (checked_append 17352 10 3 partners8373_17352 partners8373_17362)))))

theorem coverRun8373 : (List.range' 8373 1).all checkCoverage=true :=
  cornerCoverage8373
set_option maxRecDepth 20000 in
theorem coverRun8374 : (List.range' 8374 2).all checkCoverage=true := indexed_coverage_range 8374 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8376_12714 : (List.range' 12714 5).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12719 : (List.range' 12719 5).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12724 : (List.range' 12724 5).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12729 : (List.range' 12729 5).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12734 : (List.range' 12734 5).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12739 : (List.range' 12739 5).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12744 : (List.range' 12744 5).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12749 : (List.range' 12749 10).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12759 : (List.range' 12759 10).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12769 : (List.range' 12769 10).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12779 : (List.range' 12779 10).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12789 : (List.range' 12789 10).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12799 : (List.range' 12799 10).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12809 : (List.range' 12809 10).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8376_12819 : (List.range' 12819 8).all (neighborCheck 8376)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8376 : (List.range' 8376 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8376 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 35 78
    (checked_append 12714 15 20
      (checked_append 12714 5 10
        partners8376_12714
        (checked_append 12719 5 5 partners8376_12719 partners8376_12724))
      (checked_append 12729 10 10
        (checked_append 12729 5 5 partners8376_12729 partners8376_12734)
        (checked_append 12739 5 5 partners8376_12739 partners8376_12744)))
    (checked_append 12749 40 38
      (checked_append 12749 20 20
        (checked_append 12749 10 10 partners8376_12749 partners8376_12759)
        (checked_append 12769 10 10 partners8376_12769 partners8376_12779))
      (checked_append 12789 20 18
        (checked_append 12789 10 10 partners8376_12789 partners8376_12799)
        (checked_append 12809 10 8 partners8376_12809 partners8376_12819)))))

theorem coverRun8376 : (List.range' 8376 1).all checkCoverage=true :=
  cornerCoverage8376
set_option maxRecDepth 20000 in
theorem coverRun8377 : (List.range' 8377 2).all checkCoverage=true := indexed_coverage_range 8377 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar15_3 (a : Nat) (lo : 8361≤a) (hi : a<8379) : checkCoverage a=true := by
  by_cases s8370 : a<8370
  ·
    by_cases s8365 : a<8365
    ·
      by_cases s8362 : a<8362
      ·
        exact List.all_eq_true.mp coverRun8361 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8364 : a<8364
        ·
          exact List.all_eq_true.mp coverRun8362 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8364 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8367 : a<8367
      ·
        exact List.all_eq_true.mp coverRun8365 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8368 : a<8368
        ·
          exact List.all_eq_true.mp coverRun8367 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8374 : a<8374
    ·
      by_cases s8371 : a<8371
      ·
        exact List.all_eq_true.mp coverRun8370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8373 : a<8373
        ·
          exact List.all_eq_true.mp coverRun8371 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8373 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8376 : a<8376
      ·
        exact List.all_eq_true.mp coverRun8374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8377 : a<8377
        ·
          exact List.all_eq_true.mp coverRun8376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8377 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
