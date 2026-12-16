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
theorem coverRun33154 : (List.range' 33154 9).all checkCoverage=true := indexed_coverage_range 33154 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33163 : (List.range' 33163 9).all checkCoverage=true := indexed_coverage_range 33163 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33172 : (List.range' 33172 9).all checkCoverage=true := indexed_coverage_range 33172 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33181 : (List.range' 33181 8).all checkCoverage=true := indexed_coverage_range 33181 8 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33189_14831 : (List.range' 14831 5).all (neighborCheck 33189)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33189_14836 : (List.range' 14836 5).all (neighborCheck 33189)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33189_14841 : (List.range' 14841 2).all (neighborCheck 33189)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33189 : (List.range' 33189 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33189 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 5 7
    partners33189_14831
    (checked_append 14836 5 2 partners33189_14836 partners33189_14841)))

theorem coverRun33189 : (List.range' 33189 1).all checkCoverage=true :=
  cornerCoverage33189
set_option maxRecDepth 20000 in
private theorem partners33190_17365 : (List.range' 17365 6).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17371 : (List.range' 17371 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17376 : (List.range' 17376 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17381 : (List.range' 17381 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17386 : (List.range' 17386 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17391 : (List.range' 17391 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17396 : (List.range' 17396 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17401 : (List.range' 17401 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17406 : (List.range' 17406 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17411 : (List.range' 17411 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17416 : (List.range' 17416 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17421 : (List.range' 17421 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17426 : (List.range' 17426 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17431 : (List.range' 17431 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17436 : (List.range' 17436 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17441 : (List.range' 17441 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17446 : (List.range' 17446 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17451 : (List.range' 17451 5).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33190_17456 : (List.range' 17456 4).all (neighborCheck 33190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33190 : (List.range' 33190 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33190 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 21 25
      (checked_append 17365 11 10
        (checked_append 17365 6 5 partners33190_17365 partners33190_17371)
        (checked_append 17376 5 5 partners33190_17376 partners33190_17381))
      (checked_append 17386 10 15
        (checked_append 17386 5 5 partners33190_17386 partners33190_17391)
        (checked_append 17396 5 10
          partners33190_17396
          (checked_append 17401 5 5 partners33190_17401 partners33190_17406))))
    (checked_append 17411 25 24
      (checked_append 17411 10 15
        (checked_append 17411 5 5 partners33190_17411 partners33190_17416)
        (checked_append 17421 5 10
          partners33190_17421
          (checked_append 17426 5 5 partners33190_17426 partners33190_17431)))
      (checked_append 17436 10 14
        (checked_append 17436 5 5 partners33190_17436 partners33190_17441)
        (checked_append 17446 5 9
          partners33190_17446
          (checked_append 17451 5 4 partners33190_17451 partners33190_17456))))))

theorem coverRun33190 : (List.range' 33190 1).all checkCoverage=true :=
  cornerCoverage33190
set_option maxRecDepth 20000 in
private theorem partners33191_12827 : (List.range' 12827 6).all (neighborCheck 33191)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33191_12833 : (List.range' 12833 5).all (neighborCheck 33191)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33191_12838 : (List.range' 12838 5).all (neighborCheck 33191)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33191_12843 : (List.range' 12843 5).all (neighborCheck 33191)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33191_12848 : (List.range' 12848 1).all (neighborCheck 33191)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33191 : (List.range' 33191 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33191 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 6 5 partners33191_12827 partners33191_12833)
    (checked_append 12838 5 6
      partners33191_12838
      (checked_append 12843 5 1 partners33191_12843 partners33191_12848))))

theorem coverRun33191 : (List.range' 33191 1).all checkCoverage=true :=
  cornerCoverage33191
set_option maxRecDepth 20000 in
private theorem partners33192_12827 : (List.range' 12827 6).all (neighborCheck 33192)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33192_12833 : (List.range' 12833 5).all (neighborCheck 33192)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33192_12838 : (List.range' 12838 5).all (neighborCheck 33192)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33192_12843 : (List.range' 12843 5).all (neighborCheck 33192)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33192_12848 : (List.range' 12848 1).all (neighborCheck 33192)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33192 : (List.range' 33192 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33192 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 6 5 partners33192_12827 partners33192_12833)
    (checked_append 12838 5 6
      partners33192_12838
      (checked_append 12843 5 1 partners33192_12843 partners33192_12848))))

theorem coverRun33192 : (List.range' 33192 1).all checkCoverage=true :=
  cornerCoverage33192
set_option maxRecDepth 20000 in
private theorem partners33193_12649 : (List.range' 12649 6).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12655 : (List.range' 12655 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12660 : (List.range' 12660 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12665 : (List.range' 12665 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12670 : (List.range' 12670 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12675 : (List.range' 12675 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12680 : (List.range' 12680 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12685 : (List.range' 12685 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12690 : (List.range' 12690 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12695 : (List.range' 12695 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12700 : (List.range' 12700 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12705 : (List.range' 12705 5).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33193_12710 : (List.range' 12710 4).all (neighborCheck 33193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33193 : (List.range' 33193 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33193 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 31 34
    (checked_append 12649 16 15
      (checked_append 12649 6 10
        partners33193_12649
        (checked_append 12655 5 5 partners33193_12655 partners33193_12660))
      (checked_append 12665 5 10
        partners33193_12665
        (checked_append 12670 5 5 partners33193_12670 partners33193_12675)))
    (checked_append 12680 15 19
      (checked_append 12680 5 10
        partners33193_12680
        (checked_append 12685 5 5 partners33193_12685 partners33193_12690))
      (checked_append 12695 10 9
        (checked_append 12695 5 5 partners33193_12695 partners33193_12700)
        (checked_append 12705 5 4 partners33193_12705 partners33193_12710)))))

theorem coverRun33193 : (List.range' 33193 1).all checkCoverage=true :=
  cornerCoverage33193
theorem coverageStar61_5 (a : Nat) (lo : 33154≤a) (hi : a<33194) : checkCoverage a=true := by
  by_cases s33189 : a<33189
  ·
    by_cases s33172 : a<33172
    ·
      by_cases s33163 : a<33163
      ·
        exact List.all_eq_true.mp coverRun33154 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33163 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33181 : a<33181
      ·
        exact List.all_eq_true.mp coverRun33172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33181 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33191 : a<33191
    ·
      by_cases s33190 : a<33190
      ·
        exact List.all_eq_true.mp coverRun33189 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33190 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33192 : a<33192
      ·
        exact List.all_eq_true.mp coverRun33191 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33193 : a<33193
        ·
          exact List.all_eq_true.mp coverRun33192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33193 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
