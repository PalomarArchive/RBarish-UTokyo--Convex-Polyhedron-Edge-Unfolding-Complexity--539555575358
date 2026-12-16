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
private theorem partners14208_17365 : (List.range' 17365 6).all (neighborCheck 14208)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14208_17371 : (List.range' 17371 10).all (neighborCheck 14208)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14208_17381 : (List.range' 17381 10).all (neighborCheck 14208)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14208_17391 : (List.range' 17391 10).all (neighborCheck 14208)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14208_17401 : (List.range' 17401 10).all (neighborCheck 14208)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14208_17411 : (List.range' 17411 10).all (neighborCheck 14208)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14208_17421 : (List.range' 17421 10).all (neighborCheck 14208)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14208_17431 : (List.range' 17431 10).all (neighborCheck 14208)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14208_17441 : (List.range' 17441 10).all (neighborCheck 14208)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14208_17451 : (List.range' 17451 9).all (neighborCheck 14208)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14208 : (List.range' 14208 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14208 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14208_17365 partners14208_17371)
      (checked_append 17381 10 20
        partners14208_17381
        (checked_append 17391 10 10 partners14208_17391 partners14208_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14208_17411 partners14208_17421)
      (checked_append 17431 10 19
        partners14208_17431
        (checked_append 17441 10 9 partners14208_17441 partners14208_17451)))))

theorem coverRun14208 : (List.range' 14208 1).all checkCoverage=true :=
  cornerCoverage14208
set_option maxRecDepth 20000 in
theorem coverRun14209 : (List.range' 14209 2).all checkCoverage=true := indexed_coverage_range 14209 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14211_17365 : (List.range' 17365 6).all (neighborCheck 14211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14211_17371 : (List.range' 17371 10).all (neighborCheck 14211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14211_17381 : (List.range' 17381 10).all (neighborCheck 14211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14211_17391 : (List.range' 17391 10).all (neighborCheck 14211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14211_17401 : (List.range' 17401 10).all (neighborCheck 14211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14211_17411 : (List.range' 17411 10).all (neighborCheck 14211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14211_17421 : (List.range' 17421 10).all (neighborCheck 14211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14211_17431 : (List.range' 17431 10).all (neighborCheck 14211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14211_17441 : (List.range' 17441 10).all (neighborCheck 14211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14211_17451 : (List.range' 17451 9).all (neighborCheck 14211)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14211 : (List.range' 14211 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14211 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14211_17365 partners14211_17371)
      (checked_append 17381 10 20
        partners14211_17381
        (checked_append 17391 10 10 partners14211_17391 partners14211_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14211_17411 partners14211_17421)
      (checked_append 17431 10 19
        partners14211_17431
        (checked_append 17441 10 9 partners14211_17441 partners14211_17451)))))

theorem coverRun14211 : (List.range' 14211 1).all checkCoverage=true :=
  cornerCoverage14211
set_option maxRecDepth 20000 in
theorem coverRun14212 : (List.range' 14212 2).all checkCoverage=true := indexed_coverage_range 14212 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14214_17365 : (List.range' 17365 6).all (neighborCheck 14214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14214_17371 : (List.range' 17371 10).all (neighborCheck 14214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14214_17381 : (List.range' 17381 10).all (neighborCheck 14214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14214_17391 : (List.range' 17391 10).all (neighborCheck 14214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14214_17401 : (List.range' 17401 10).all (neighborCheck 14214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14214_17411 : (List.range' 17411 10).all (neighborCheck 14214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14214_17421 : (List.range' 17421 10).all (neighborCheck 14214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14214_17431 : (List.range' 17431 10).all (neighborCheck 14214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14214_17441 : (List.range' 17441 10).all (neighborCheck 14214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14214_17451 : (List.range' 17451 9).all (neighborCheck 14214)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14214 : (List.range' 14214 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14214 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14214_17365 partners14214_17371)
      (checked_append 17381 10 20
        partners14214_17381
        (checked_append 17391 10 10 partners14214_17391 partners14214_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14214_17411 partners14214_17421)
      (checked_append 17431 10 19
        partners14214_17431
        (checked_append 17441 10 9 partners14214_17441 partners14214_17451)))))

theorem coverRun14214 : (List.range' 14214 1).all checkCoverage=true :=
  cornerCoverage14214
set_option maxRecDepth 20000 in
theorem coverRun14215 : (List.range' 14215 2).all checkCoverage=true := indexed_coverage_range 14215 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14217_17365 : (List.range' 17365 6).all (neighborCheck 14217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14217_17371 : (List.range' 17371 10).all (neighborCheck 14217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14217_17381 : (List.range' 17381 10).all (neighborCheck 14217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14217_17391 : (List.range' 17391 10).all (neighborCheck 14217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14217_17401 : (List.range' 17401 10).all (neighborCheck 14217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14217_17411 : (List.range' 17411 10).all (neighborCheck 14217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14217_17421 : (List.range' 17421 10).all (neighborCheck 14217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14217_17431 : (List.range' 17431 10).all (neighborCheck 14217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14217_17441 : (List.range' 17441 10).all (neighborCheck 14217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14217_17451 : (List.range' 17451 9).all (neighborCheck 14217)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14217 : (List.range' 14217 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14217 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14217_17365 partners14217_17371)
      (checked_append 17381 10 20
        partners14217_17381
        (checked_append 17391 10 10 partners14217_17391 partners14217_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14217_17411 partners14217_17421)
      (checked_append 17431 10 19
        partners14217_17431
        (checked_append 17441 10 9 partners14217_17441 partners14217_17451)))))

theorem coverRun14217 : (List.range' 14217 1).all checkCoverage=true :=
  cornerCoverage14217
set_option maxRecDepth 20000 in
theorem coverRun14218 : (List.range' 14218 2).all checkCoverage=true := indexed_coverage_range 14218 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14220_17365 : (List.range' 17365 6).all (neighborCheck 14220)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14220_17371 : (List.range' 17371 10).all (neighborCheck 14220)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14220_17381 : (List.range' 17381 10).all (neighborCheck 14220)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14220_17391 : (List.range' 17391 10).all (neighborCheck 14220)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14220_17401 : (List.range' 17401 10).all (neighborCheck 14220)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14220_17411 : (List.range' 17411 10).all (neighborCheck 14220)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14220_17421 : (List.range' 17421 10).all (neighborCheck 14220)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14220_17431 : (List.range' 17431 10).all (neighborCheck 14220)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14220_17441 : (List.range' 17441 10).all (neighborCheck 14220)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14220_17451 : (List.range' 17451 9).all (neighborCheck 14220)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14220 : (List.range' 14220 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14220 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14220_17365 partners14220_17371)
      (checked_append 17381 10 20
        partners14220_17381
        (checked_append 17391 10 10 partners14220_17391 partners14220_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14220_17411 partners14220_17421)
      (checked_append 17431 10 19
        partners14220_17431
        (checked_append 17441 10 9 partners14220_17441 partners14220_17451)))))

theorem coverRun14220 : (List.range' 14220 1).all checkCoverage=true :=
  cornerCoverage14220
set_option maxRecDepth 20000 in
theorem coverRun14221 : (List.range' 14221 16).all checkCoverage=true := indexed_coverage_range 14221 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14237 : (List.range' 14237 16).all checkCoverage=true := indexed_coverage_range 14237 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14253 : (List.range' 14253 16).all checkCoverage=true := indexed_coverage_range 14253 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14269 : (List.range' 14269 16).all checkCoverage=true := indexed_coverage_range 14269 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14285 : (List.range' 14285 16).all checkCoverage=true := indexed_coverage_range 14285 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14301 : (List.range' 14301 16).all checkCoverage=true := indexed_coverage_range 14301 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14317 : (List.range' 14317 16).all checkCoverage=true := indexed_coverage_range 14317 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14333 : (List.range' 14333 16).all checkCoverage=true := indexed_coverage_range 14333 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14349 : (List.range' 14349 16).all checkCoverage=true := indexed_coverage_range 14349 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14365 : (List.range' 14365 16).all checkCoverage=true := indexed_coverage_range 14365 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14381 : (List.range' 14381 7).all checkCoverage=true := indexed_coverage_range 14381 7 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar26_2 (a : Nat) (lo : 14208≤a) (hi : a<14388) : checkCoverage a=true := by
  by_cases s14237 : a<14237
  ·
    by_cases s14215 : a<14215
    ·
      by_cases s14211 : a<14211
      ·
        by_cases s14209 : a<14209
        ·
          exact List.all_eq_true.mp coverRun14208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14209 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14212 : a<14212
        ·
          exact List.all_eq_true.mp coverRun14211 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14214 : a<14214
          ·
            exact List.all_eq_true.mp coverRun14212 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun14214 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14218 : a<14218
      ·
        by_cases s14217 : a<14217
        ·
          exact List.all_eq_true.mp coverRun14215 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14217 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14220 : a<14220
        ·
          exact List.all_eq_true.mp coverRun14218 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14221 : a<14221
          ·
            exact List.all_eq_true.mp coverRun14220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun14221 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14317 : a<14317
    ·
      by_cases s14269 : a<14269
      ·
        by_cases s14253 : a<14253
        ·
          exact List.all_eq_true.mp coverRun14237 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14253 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14285 : a<14285
        ·
          exact List.all_eq_true.mp coverRun14269 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14301 : a<14301
          ·
            exact List.all_eq_true.mp coverRun14285 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun14301 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14349 : a<14349
      ·
        by_cases s14333 : a<14333
        ·
          exact List.all_eq_true.mp coverRun14317 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14333 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14365 : a<14365
        ·
          exact List.all_eq_true.mp coverRun14349 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14381 : a<14381
          ·
            exact List.all_eq_true.mp coverRun14365 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun14381 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
