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
private theorem partners8343_17287 : (List.range' 17287 5).all (neighborCheck 8343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8343_17292 : (List.range' 17292 5).all (neighborCheck 8343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8343_17297 : (List.range' 17297 5).all (neighborCheck 8343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8343_17302 : (List.range' 17302 10).all (neighborCheck 8343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8343_17312 : (List.range' 17312 10).all (neighborCheck 8343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8343_17322 : (List.range' 17322 10).all (neighborCheck 8343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8343_17332 : (List.range' 17332 10).all (neighborCheck 8343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8343_17342 : (List.range' 17342 10).all (neighborCheck 8343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8343_17352 : (List.range' 17352 10).all (neighborCheck 8343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8343_17362 : (List.range' 17362 3).all (neighborCheck 8343)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8343 : (List.range' 8343 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8343 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8343_17287 partners8343_17292)
      (checked_append 17297 5 20
        partners8343_17297
        (checked_append 17302 10 10 partners8343_17302 partners8343_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8343_17322 partners8343_17332)
      (checked_append 17342 10 13
        partners8343_17342
        (checked_append 17352 10 3 partners8343_17352 partners8343_17362)))))

theorem coverRun8343 : (List.range' 8343 1).all checkCoverage=true :=
  cornerCoverage8343
set_option maxRecDepth 20000 in
theorem coverRun8344 : (List.range' 8344 2).all checkCoverage=true := indexed_coverage_range 8344 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8346_17287 : (List.range' 17287 5).all (neighborCheck 8346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8346_17292 : (List.range' 17292 5).all (neighborCheck 8346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8346_17297 : (List.range' 17297 5).all (neighborCheck 8346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8346_17302 : (List.range' 17302 10).all (neighborCheck 8346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8346_17312 : (List.range' 17312 10).all (neighborCheck 8346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8346_17322 : (List.range' 17322 10).all (neighborCheck 8346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8346_17332 : (List.range' 17332 10).all (neighborCheck 8346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8346_17342 : (List.range' 17342 10).all (neighborCheck 8346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8346_17352 : (List.range' 17352 10).all (neighborCheck 8346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8346_17362 : (List.range' 17362 3).all (neighborCheck 8346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8346 : (List.range' 8346 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8346 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8346_17287 partners8346_17292)
      (checked_append 17297 5 20
        partners8346_17297
        (checked_append 17302 10 10 partners8346_17302 partners8346_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8346_17322 partners8346_17332)
      (checked_append 17342 10 13
        partners8346_17342
        (checked_append 17352 10 3 partners8346_17352 partners8346_17362)))))

theorem coverRun8346 : (List.range' 8346 1).all checkCoverage=true :=
  cornerCoverage8346
set_option maxRecDepth 20000 in
theorem coverRun8347 : (List.range' 8347 2).all checkCoverage=true := indexed_coverage_range 8347 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8349_17287 : (List.range' 17287 5).all (neighborCheck 8349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8349_17292 : (List.range' 17292 5).all (neighborCheck 8349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8349_17297 : (List.range' 17297 5).all (neighborCheck 8349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8349_17302 : (List.range' 17302 10).all (neighborCheck 8349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8349_17312 : (List.range' 17312 10).all (neighborCheck 8349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8349_17322 : (List.range' 17322 10).all (neighborCheck 8349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8349_17332 : (List.range' 17332 10).all (neighborCheck 8349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8349_17342 : (List.range' 17342 10).all (neighborCheck 8349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8349_17352 : (List.range' 17352 10).all (neighborCheck 8349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8349_17362 : (List.range' 17362 3).all (neighborCheck 8349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8349 : (List.range' 8349 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8349 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8349_17287 partners8349_17292)
      (checked_append 17297 5 20
        partners8349_17297
        (checked_append 17302 10 10 partners8349_17302 partners8349_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8349_17322 partners8349_17332)
      (checked_append 17342 10 13
        partners8349_17342
        (checked_append 17352 10 3 partners8349_17352 partners8349_17362)))))

theorem coverRun8349 : (List.range' 8349 1).all checkCoverage=true :=
  cornerCoverage8349
set_option maxRecDepth 20000 in
theorem coverRun8350 : (List.range' 8350 2).all checkCoverage=true := indexed_coverage_range 8350 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8352_17287 : (List.range' 17287 5).all (neighborCheck 8352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8352_17292 : (List.range' 17292 5).all (neighborCheck 8352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8352_17297 : (List.range' 17297 5).all (neighborCheck 8352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8352_17302 : (List.range' 17302 10).all (neighborCheck 8352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8352_17312 : (List.range' 17312 10).all (neighborCheck 8352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8352_17322 : (List.range' 17322 10).all (neighborCheck 8352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8352_17332 : (List.range' 17332 10).all (neighborCheck 8352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8352_17342 : (List.range' 17342 10).all (neighborCheck 8352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8352_17352 : (List.range' 17352 10).all (neighborCheck 8352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8352_17362 : (List.range' 17362 3).all (neighborCheck 8352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8352 : (List.range' 8352 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8352 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8352_17287 partners8352_17292)
      (checked_append 17297 5 20
        partners8352_17297
        (checked_append 17302 10 10 partners8352_17302 partners8352_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8352_17322 partners8352_17332)
      (checked_append 17342 10 13
        partners8352_17342
        (checked_append 17352 10 3 partners8352_17352 partners8352_17362)))))

theorem coverRun8352 : (List.range' 8352 1).all checkCoverage=true :=
  cornerCoverage8352
set_option maxRecDepth 20000 in
theorem coverRun8353 : (List.range' 8353 2).all checkCoverage=true := indexed_coverage_range 8353 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8355_17287 : (List.range' 17287 5).all (neighborCheck 8355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8355_17292 : (List.range' 17292 5).all (neighborCheck 8355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8355_17297 : (List.range' 17297 5).all (neighborCheck 8355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8355_17302 : (List.range' 17302 10).all (neighborCheck 8355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8355_17312 : (List.range' 17312 10).all (neighborCheck 8355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8355_17322 : (List.range' 17322 10).all (neighborCheck 8355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8355_17332 : (List.range' 17332 10).all (neighborCheck 8355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8355_17342 : (List.range' 17342 10).all (neighborCheck 8355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8355_17352 : (List.range' 17352 10).all (neighborCheck 8355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8355_17362 : (List.range' 17362 3).all (neighborCheck 8355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8355 : (List.range' 8355 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8355 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8355_17287 partners8355_17292)
      (checked_append 17297 5 20
        partners8355_17297
        (checked_append 17302 10 10 partners8355_17302 partners8355_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8355_17322 partners8355_17332)
      (checked_append 17342 10 13
        partners8355_17342
        (checked_append 17352 10 3 partners8355_17352 partners8355_17362)))))

theorem coverRun8355 : (List.range' 8355 1).all checkCoverage=true :=
  cornerCoverage8355
set_option maxRecDepth 20000 in
theorem coverRun8356 : (List.range' 8356 2).all checkCoverage=true := indexed_coverage_range 8356 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8358_17287 : (List.range' 17287 5).all (neighborCheck 8358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8358_17292 : (List.range' 17292 5).all (neighborCheck 8358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8358_17297 : (List.range' 17297 5).all (neighborCheck 8358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8358_17302 : (List.range' 17302 10).all (neighborCheck 8358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8358_17312 : (List.range' 17312 10).all (neighborCheck 8358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8358_17322 : (List.range' 17322 10).all (neighborCheck 8358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8358_17332 : (List.range' 17332 10).all (neighborCheck 8358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8358_17342 : (List.range' 17342 10).all (neighborCheck 8358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8358_17352 : (List.range' 17352 10).all (neighborCheck 8358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8358_17362 : (List.range' 17362 3).all (neighborCheck 8358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8358 : (List.range' 8358 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8358 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8358_17287 partners8358_17292)
      (checked_append 17297 5 20
        partners8358_17297
        (checked_append 17302 10 10 partners8358_17302 partners8358_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8358_17322 partners8358_17332)
      (checked_append 17342 10 13
        partners8358_17342
        (checked_append 17352 10 3 partners8358_17352 partners8358_17362)))))

theorem coverRun8358 : (List.range' 8358 1).all checkCoverage=true :=
  cornerCoverage8358
set_option maxRecDepth 20000 in
theorem coverRun8359 : (List.range' 8359 2).all checkCoverage=true := indexed_coverage_range 8359 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar15_2 (a : Nat) (lo : 8343≤a) (hi : a<8361) : checkCoverage a=true := by
  by_cases s8352 : a<8352
  ·
    by_cases s8347 : a<8347
    ·
      by_cases s8344 : a<8344
      ·
        exact List.all_eq_true.mp coverRun8343 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8346 : a<8346
        ·
          exact List.all_eq_true.mp coverRun8344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8346 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8349 : a<8349
      ·
        exact List.all_eq_true.mp coverRun8347 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8350 : a<8350
        ·
          exact List.all_eq_true.mp coverRun8349 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8356 : a<8356
    ·
      by_cases s8353 : a<8353
      ·
        exact List.all_eq_true.mp coverRun8352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8355 : a<8355
        ·
          exact List.all_eq_true.mp coverRun8353 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8355 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8358 : a<8358
      ·
        exact List.all_eq_true.mp coverRun8356 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8359 : a<8359
        ·
          exact List.all_eq_true.mp coverRun8358 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8359 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
