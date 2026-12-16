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
private theorem partners33198_17365 : (List.range' 17365 6).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17371 : (List.range' 17371 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17376 : (List.range' 17376 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17381 : (List.range' 17381 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17386 : (List.range' 17386 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17391 : (List.range' 17391 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17396 : (List.range' 17396 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17401 : (List.range' 17401 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17406 : (List.range' 17406 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17411 : (List.range' 17411 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17416 : (List.range' 17416 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17421 : (List.range' 17421 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17426 : (List.range' 17426 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17431 : (List.range' 17431 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17436 : (List.range' 17436 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17441 : (List.range' 17441 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17446 : (List.range' 17446 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17451 : (List.range' 17451 5).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33198_17456 : (List.range' 17456 4).all (neighborCheck 33198)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33198 : (List.range' 33198 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33198 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 21 25
      (checked_append 17365 11 10
        (checked_append 17365 6 5 partners33198_17365 partners33198_17371)
        (checked_append 17376 5 5 partners33198_17376 partners33198_17381))
      (checked_append 17386 10 15
        (checked_append 17386 5 5 partners33198_17386 partners33198_17391)
        (checked_append 17396 5 10
          partners33198_17396
          (checked_append 17401 5 5 partners33198_17401 partners33198_17406))))
    (checked_append 17411 25 24
      (checked_append 17411 10 15
        (checked_append 17411 5 5 partners33198_17411 partners33198_17416)
        (checked_append 17421 5 10
          partners33198_17421
          (checked_append 17426 5 5 partners33198_17426 partners33198_17431)))
      (checked_append 17436 10 14
        (checked_append 17436 5 5 partners33198_17436 partners33198_17441)
        (checked_append 17446 5 9
          partners33198_17446
          (checked_append 17451 5 4 partners33198_17451 partners33198_17456))))))

theorem coverRun33198 : (List.range' 33198 1).all checkCoverage=true :=
  cornerCoverage33198
set_option maxRecDepth 20000 in
private theorem partners33199_12649 : (List.range' 12649 6).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12655 : (List.range' 12655 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12660 : (List.range' 12660 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12665 : (List.range' 12665 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12670 : (List.range' 12670 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12675 : (List.range' 12675 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12680 : (List.range' 12680 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12685 : (List.range' 12685 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12690 : (List.range' 12690 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12695 : (List.range' 12695 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12700 : (List.range' 12700 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12705 : (List.range' 12705 5).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33199_12710 : (List.range' 12710 4).all (neighborCheck 33199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33199 : (List.range' 33199 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33199 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 31 34
    (checked_append 12649 16 15
      (checked_append 12649 6 10
        partners33199_12649
        (checked_append 12655 5 5 partners33199_12655 partners33199_12660))
      (checked_append 12665 5 10
        partners33199_12665
        (checked_append 12670 5 5 partners33199_12670 partners33199_12675)))
    (checked_append 12680 15 19
      (checked_append 12680 5 10
        partners33199_12680
        (checked_append 12685 5 5 partners33199_12685 partners33199_12690))
      (checked_append 12695 10 9
        (checked_append 12695 5 5 partners33199_12695 partners33199_12700)
        (checked_append 12705 5 4 partners33199_12705 partners33199_12710)))))

theorem coverRun33199 : (List.range' 33199 1).all checkCoverage=true :=
  cornerCoverage33199
set_option maxRecDepth 20000 in
theorem coverRun33200 : (List.range' 33200 1).all checkCoverage=true := indexed_coverage_range 33200 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33201_12649 : (List.range' 12649 6).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12655 : (List.range' 12655 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12660 : (List.range' 12660 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12665 : (List.range' 12665 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12670 : (List.range' 12670 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12675 : (List.range' 12675 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12680 : (List.range' 12680 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12685 : (List.range' 12685 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12690 : (List.range' 12690 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12695 : (List.range' 12695 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12700 : (List.range' 12700 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12705 : (List.range' 12705 5).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33201_12710 : (List.range' 12710 4).all (neighborCheck 33201)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33201 : (List.range' 33201 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33201 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 31 34
    (checked_append 12649 16 15
      (checked_append 12649 6 10
        partners33201_12649
        (checked_append 12655 5 5 partners33201_12655 partners33201_12660))
      (checked_append 12665 5 10
        partners33201_12665
        (checked_append 12670 5 5 partners33201_12670 partners33201_12675)))
    (checked_append 12680 15 19
      (checked_append 12680 5 10
        partners33201_12680
        (checked_append 12685 5 5 partners33201_12685 partners33201_12690))
      (checked_append 12695 10 9
        (checked_append 12695 5 5 partners33201_12695 partners33201_12700)
        (checked_append 12705 5 4 partners33201_12705 partners33201_12710)))))

theorem coverRun33201 : (List.range' 33201 1).all checkCoverage=true :=
  cornerCoverage33201
set_option maxRecDepth 20000 in
private theorem partners33202_12827 : (List.range' 12827 6).all (neighborCheck 33202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33202_12833 : (List.range' 12833 5).all (neighborCheck 33202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33202_12838 : (List.range' 12838 5).all (neighborCheck 33202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33202_12843 : (List.range' 12843 5).all (neighborCheck 33202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33202_12848 : (List.range' 12848 1).all (neighborCheck 33202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33202 : (List.range' 33202 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33202 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 6 5 partners33202_12827 partners33202_12833)
    (checked_append 12838 5 6
      partners33202_12838
      (checked_append 12843 5 1 partners33202_12843 partners33202_12848))))

set_option maxRecDepth 20000 in
private theorem cornerBlock33203 : (List.range' 33203 1).all checkCoverage=true := indexed_coverage_range 33203 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33202 : (List.range' 33202 2).all checkCoverage=true :=
  (checked_append 33202 1 1 cornerCoverage33202 cornerBlock33203)
set_option maxRecDepth 20000 in
private theorem partners33204_12827 : (List.range' 12827 6).all (neighborCheck 33204)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33204_12833 : (List.range' 12833 5).all (neighborCheck 33204)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33204_12838 : (List.range' 12838 5).all (neighborCheck 33204)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33204_12843 : (List.range' 12843 5).all (neighborCheck 33204)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33204_12848 : (List.range' 12848 1).all (neighborCheck 33204)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33204 : (List.range' 33204 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33204 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 6 5 partners33204_12827 partners33204_12833)
    (checked_append 12838 5 6
      partners33204_12838
      (checked_append 12843 5 1 partners33204_12843 partners33204_12848))))

theorem coverRun33204 : (List.range' 33204 1).all checkCoverage=true :=
  cornerCoverage33204
set_option maxRecDepth 20000 in
private theorem partners33205_9513 : (List.range' 9513 6).all (neighborCheck 33205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33205_9519 : (List.range' 9519 5).all (neighborCheck 33205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33205_9524 : (List.range' 9524 5).all (neighborCheck 33205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33205_9529 : (List.range' 9529 3).all (neighborCheck 33205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33205 : (List.range' 33205 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33205 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 6 5 partners33205_9513 partners33205_9519)
    (checked_append 9524 5 3 partners33205_9524 partners33205_9529)))

theorem coverRun33205 : (List.range' 33205 1).all checkCoverage=true :=
  cornerCoverage33205
set_option maxRecDepth 20000 in
private theorem partners33206_9535 : (List.range' 9535 5).all (neighborCheck 33206)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33206_9540 : (List.range' 9540 5).all (neighborCheck 33206)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33206_9545 : (List.range' 9545 2).all (neighborCheck 33206)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33206 : (List.range' 33206 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33206 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 5 7
    partners33206_9535
    (checked_append 9540 5 2 partners33206_9540 partners33206_9545)))

theorem coverRun33206 : (List.range' 33206 1).all checkCoverage=true :=
  cornerCoverage33206
set_option maxRecDepth 20000 in
private theorem partners33207_9513 : (List.range' 9513 6).all (neighborCheck 33207)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33207_9519 : (List.range' 9519 5).all (neighborCheck 33207)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33207_9524 : (List.range' 9524 5).all (neighborCheck 33207)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33207_9529 : (List.range' 9529 3).all (neighborCheck 33207)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33207 : (List.range' 33207 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33207 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 6 5 partners33207_9513 partners33207_9519)
    (checked_append 9524 5 3 partners33207_9524 partners33207_9529)))

theorem coverRun33207 : (List.range' 33207 1).all checkCoverage=true :=
  cornerCoverage33207
theorem coverageStar61_7 (a : Nat) (lo : 33198≤a) (hi : a<33208) : checkCoverage a=true := by
  by_cases s33202 : a<33202
  ·
    by_cases s33200 : a<33200
    ·
      by_cases s33199 : a<33199
      ·
        exact List.all_eq_true.mp coverRun33198 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33199 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33201 : a<33201
      ·
        exact List.all_eq_true.mp coverRun33200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33201 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33205 : a<33205
    ·
      by_cases s33204 : a<33204
      ·
        exact List.all_eq_true.mp coverRun33202 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33204 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33206 : a<33206
      ·
        exact List.all_eq_true.mp coverRun33205 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33207 : a<33207
        ·
          exact List.all_eq_true.mp coverRun33206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33207 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
