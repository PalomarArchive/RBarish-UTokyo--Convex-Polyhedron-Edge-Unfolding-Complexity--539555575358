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
private theorem partners14190_17365 : (List.range' 17365 6).all (neighborCheck 14190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14190_17371 : (List.range' 17371 10).all (neighborCheck 14190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14190_17381 : (List.range' 17381 10).all (neighborCheck 14190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14190_17391 : (List.range' 17391 10).all (neighborCheck 14190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14190_17401 : (List.range' 17401 10).all (neighborCheck 14190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14190_17411 : (List.range' 17411 10).all (neighborCheck 14190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14190_17421 : (List.range' 17421 10).all (neighborCheck 14190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14190_17431 : (List.range' 17431 10).all (neighborCheck 14190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14190_17441 : (List.range' 17441 10).all (neighborCheck 14190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14190_17451 : (List.range' 17451 9).all (neighborCheck 14190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14190 : (List.range' 14190 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14190 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14190_17365 partners14190_17371)
      (checked_append 17381 10 20
        partners14190_17381
        (checked_append 17391 10 10 partners14190_17391 partners14190_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14190_17411 partners14190_17421)
      (checked_append 17431 10 19
        partners14190_17431
        (checked_append 17441 10 9 partners14190_17441 partners14190_17451)))))

theorem coverRun14190 : (List.range' 14190 1).all checkCoverage=true :=
  cornerCoverage14190
set_option maxRecDepth 20000 in
theorem coverRun14191 : (List.range' 14191 2).all checkCoverage=true := indexed_coverage_range 14191 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14193_17365 : (List.range' 17365 6).all (neighborCheck 14193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14193_17371 : (List.range' 17371 10).all (neighborCheck 14193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14193_17381 : (List.range' 17381 10).all (neighborCheck 14193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14193_17391 : (List.range' 17391 10).all (neighborCheck 14193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14193_17401 : (List.range' 17401 10).all (neighborCheck 14193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14193_17411 : (List.range' 17411 10).all (neighborCheck 14193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14193_17421 : (List.range' 17421 10).all (neighborCheck 14193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14193_17431 : (List.range' 17431 10).all (neighborCheck 14193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14193_17441 : (List.range' 17441 10).all (neighborCheck 14193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14193_17451 : (List.range' 17451 9).all (neighborCheck 14193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14193 : (List.range' 14193 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14193 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14193_17365 partners14193_17371)
      (checked_append 17381 10 20
        partners14193_17381
        (checked_append 17391 10 10 partners14193_17391 partners14193_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14193_17411 partners14193_17421)
      (checked_append 17431 10 19
        partners14193_17431
        (checked_append 17441 10 9 partners14193_17441 partners14193_17451)))))

theorem coverRun14193 : (List.range' 14193 1).all checkCoverage=true :=
  cornerCoverage14193
set_option maxRecDepth 20000 in
theorem coverRun14194 : (List.range' 14194 2).all checkCoverage=true := indexed_coverage_range 14194 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14196_17365 : (List.range' 17365 6).all (neighborCheck 14196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14196_17371 : (List.range' 17371 10).all (neighborCheck 14196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14196_17381 : (List.range' 17381 10).all (neighborCheck 14196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14196_17391 : (List.range' 17391 10).all (neighborCheck 14196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14196_17401 : (List.range' 17401 10).all (neighborCheck 14196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14196_17411 : (List.range' 17411 10).all (neighborCheck 14196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14196_17421 : (List.range' 17421 10).all (neighborCheck 14196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14196_17431 : (List.range' 17431 10).all (neighborCheck 14196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14196_17441 : (List.range' 17441 10).all (neighborCheck 14196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14196_17451 : (List.range' 17451 9).all (neighborCheck 14196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14196 : (List.range' 14196 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14196 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14196_17365 partners14196_17371)
      (checked_append 17381 10 20
        partners14196_17381
        (checked_append 17391 10 10 partners14196_17391 partners14196_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14196_17411 partners14196_17421)
      (checked_append 17431 10 19
        partners14196_17431
        (checked_append 17441 10 9 partners14196_17441 partners14196_17451)))))

theorem coverRun14196 : (List.range' 14196 1).all checkCoverage=true :=
  cornerCoverage14196
set_option maxRecDepth 20000 in
theorem coverRun14197 : (List.range' 14197 2).all checkCoverage=true := indexed_coverage_range 14197 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14199_17365 : (List.range' 17365 6).all (neighborCheck 14199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14199_17371 : (List.range' 17371 10).all (neighborCheck 14199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14199_17381 : (List.range' 17381 10).all (neighborCheck 14199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14199_17391 : (List.range' 17391 10).all (neighborCheck 14199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14199_17401 : (List.range' 17401 10).all (neighborCheck 14199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14199_17411 : (List.range' 17411 10).all (neighborCheck 14199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14199_17421 : (List.range' 17421 10).all (neighborCheck 14199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14199_17431 : (List.range' 17431 10).all (neighborCheck 14199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14199_17441 : (List.range' 17441 10).all (neighborCheck 14199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14199_17451 : (List.range' 17451 9).all (neighborCheck 14199)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14199 : (List.range' 14199 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14199 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14199_17365 partners14199_17371)
      (checked_append 17381 10 20
        partners14199_17381
        (checked_append 17391 10 10 partners14199_17391 partners14199_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14199_17411 partners14199_17421)
      (checked_append 17431 10 19
        partners14199_17431
        (checked_append 17441 10 9 partners14199_17441 partners14199_17451)))))

theorem coverRun14199 : (List.range' 14199 1).all checkCoverage=true :=
  cornerCoverage14199
set_option maxRecDepth 20000 in
theorem coverRun14200 : (List.range' 14200 2).all checkCoverage=true := indexed_coverage_range 14200 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14202_17365 : (List.range' 17365 6).all (neighborCheck 14202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14202_17371 : (List.range' 17371 10).all (neighborCheck 14202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14202_17381 : (List.range' 17381 10).all (neighborCheck 14202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14202_17391 : (List.range' 17391 10).all (neighborCheck 14202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14202_17401 : (List.range' 17401 10).all (neighborCheck 14202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14202_17411 : (List.range' 17411 10).all (neighborCheck 14202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14202_17421 : (List.range' 17421 10).all (neighborCheck 14202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14202_17431 : (List.range' 17431 10).all (neighborCheck 14202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14202_17441 : (List.range' 17441 10).all (neighborCheck 14202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14202_17451 : (List.range' 17451 9).all (neighborCheck 14202)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14202 : (List.range' 14202 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14202 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14202_17365 partners14202_17371)
      (checked_append 17381 10 20
        partners14202_17381
        (checked_append 17391 10 10 partners14202_17391 partners14202_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14202_17411 partners14202_17421)
      (checked_append 17431 10 19
        partners14202_17431
        (checked_append 17441 10 9 partners14202_17441 partners14202_17451)))))

theorem coverRun14202 : (List.range' 14202 1).all checkCoverage=true :=
  cornerCoverage14202
set_option maxRecDepth 20000 in
theorem coverRun14203 : (List.range' 14203 2).all checkCoverage=true := indexed_coverage_range 14203 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14205_17365 : (List.range' 17365 6).all (neighborCheck 14205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14205_17371 : (List.range' 17371 10).all (neighborCheck 14205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14205_17381 : (List.range' 17381 10).all (neighborCheck 14205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14205_17391 : (List.range' 17391 10).all (neighborCheck 14205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14205_17401 : (List.range' 17401 10).all (neighborCheck 14205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14205_17411 : (List.range' 17411 10).all (neighborCheck 14205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14205_17421 : (List.range' 17421 10).all (neighborCheck 14205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14205_17431 : (List.range' 17431 10).all (neighborCheck 14205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14205_17441 : (List.range' 17441 10).all (neighborCheck 14205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14205_17451 : (List.range' 17451 9).all (neighborCheck 14205)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14205 : (List.range' 14205 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14205 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14205_17365 partners14205_17371)
      (checked_append 17381 10 20
        partners14205_17381
        (checked_append 17391 10 10 partners14205_17391 partners14205_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14205_17411 partners14205_17421)
      (checked_append 17431 10 19
        partners14205_17431
        (checked_append 17441 10 9 partners14205_17441 partners14205_17451)))))

theorem coverRun14205 : (List.range' 14205 1).all checkCoverage=true :=
  cornerCoverage14205
set_option maxRecDepth 20000 in
theorem coverRun14206 : (List.range' 14206 2).all checkCoverage=true := indexed_coverage_range 14206 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar26_1 (a : Nat) (lo : 14190≤a) (hi : a<14208) : checkCoverage a=true := by
  by_cases s14199 : a<14199
  ·
    by_cases s14194 : a<14194
    ·
      by_cases s14191 : a<14191
      ·
        exact List.all_eq_true.mp coverRun14190 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14193 : a<14193
        ·
          exact List.all_eq_true.mp coverRun14191 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14193 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14196 : a<14196
      ·
        exact List.all_eq_true.mp coverRun14194 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14197 : a<14197
        ·
          exact List.all_eq_true.mp coverRun14196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14197 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14203 : a<14203
    ·
      by_cases s14200 : a<14200
      ·
        exact List.all_eq_true.mp coverRun14199 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14202 : a<14202
        ·
          exact List.all_eq_true.mp coverRun14200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14202 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14205 : a<14205
      ·
        exact List.all_eq_true.mp coverRun14203 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14206 : a<14206
        ·
          exact List.all_eq_true.mp coverRun14205 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
