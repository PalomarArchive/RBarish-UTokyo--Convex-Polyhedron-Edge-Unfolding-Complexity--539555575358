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
theorem coverRun14040 : (List.range' 14040 16).all checkCoverage=true := indexed_coverage_range 14040 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14056 : (List.range' 14056 16).all checkCoverage=true := indexed_coverage_range 14056 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14072 : (List.range' 14072 16).all checkCoverage=true := indexed_coverage_range 14072 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14088 : (List.range' 14088 16).all checkCoverage=true := indexed_coverage_range 14088 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14104 : (List.range' 14104 16).all checkCoverage=true := indexed_coverage_range 14104 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14120_17365 : (List.range' 17365 6).all (neighborCheck 14120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14120_17371 : (List.range' 17371 10).all (neighborCheck 14120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14120_17381 : (List.range' 17381 10).all (neighborCheck 14120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14120_17391 : (List.range' 17391 10).all (neighborCheck 14120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14120_17401 : (List.range' 17401 10).all (neighborCheck 14120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14120_17411 : (List.range' 17411 10).all (neighborCheck 14120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14120_17421 : (List.range' 17421 10).all (neighborCheck 14120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14120_17431 : (List.range' 17431 10).all (neighborCheck 14120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14120_17441 : (List.range' 17441 10).all (neighborCheck 14120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14120_17451 : (List.range' 17451 9).all (neighborCheck 14120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14120 : (List.range' 14120 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14120 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14120_17365 partners14120_17371)
      (checked_append 17381 10 20
        partners14120_17381
        (checked_append 17391 10 10 partners14120_17391 partners14120_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14120_17411 partners14120_17421)
      (checked_append 17431 10 19
        partners14120_17431
        (checked_append 17441 10 9 partners14120_17441 partners14120_17451)))))

theorem coverRun14120 : (List.range' 14120 1).all checkCoverage=true :=
  cornerCoverage14120
set_option maxRecDepth 20000 in
theorem coverRun14121 : (List.range' 14121 16).all checkCoverage=true := indexed_coverage_range 14121 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14137 : (List.range' 14137 3).all checkCoverage=true := indexed_coverage_range 14137 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14140_17365 : (List.range' 17365 6).all (neighborCheck 14140)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14140_17371 : (List.range' 17371 10).all (neighborCheck 14140)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14140_17381 : (List.range' 17381 10).all (neighborCheck 14140)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14140_17391 : (List.range' 17391 10).all (neighborCheck 14140)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14140_17401 : (List.range' 17401 10).all (neighborCheck 14140)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14140_17411 : (List.range' 17411 10).all (neighborCheck 14140)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14140_17421 : (List.range' 17421 10).all (neighborCheck 14140)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14140_17431 : (List.range' 17431 10).all (neighborCheck 14140)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14140_17441 : (List.range' 17441 10).all (neighborCheck 14140)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14140_17451 : (List.range' 17451 9).all (neighborCheck 14140)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14140 : (List.range' 14140 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14140 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14140_17365 partners14140_17371)
      (checked_append 17381 10 20
        partners14140_17381
        (checked_append 17391 10 10 partners14140_17391 partners14140_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14140_17411 partners14140_17421)
      (checked_append 17431 10 19
        partners14140_17431
        (checked_append 17441 10 9 partners14140_17441 partners14140_17451)))))

theorem coverRun14140 : (List.range' 14140 1).all checkCoverage=true :=
  cornerCoverage14140
set_option maxRecDepth 20000 in
theorem coverRun14141 : (List.range' 14141 16).all checkCoverage=true := indexed_coverage_range 14141 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14157 : (List.range' 14157 16).all checkCoverage=true := indexed_coverage_range 14157 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14173 : (List.range' 14173 5).all checkCoverage=true := indexed_coverage_range 14173 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14178_17365 : (List.range' 17365 6).all (neighborCheck 14178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14178_17371 : (List.range' 17371 10).all (neighborCheck 14178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14178_17381 : (List.range' 17381 10).all (neighborCheck 14178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14178_17391 : (List.range' 17391 10).all (neighborCheck 14178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14178_17401 : (List.range' 17401 10).all (neighborCheck 14178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14178_17411 : (List.range' 17411 10).all (neighborCheck 14178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14178_17421 : (List.range' 17421 10).all (neighborCheck 14178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14178_17431 : (List.range' 17431 10).all (neighborCheck 14178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14178_17441 : (List.range' 17441 10).all (neighborCheck 14178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14178_17451 : (List.range' 17451 9).all (neighborCheck 14178)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14178 : (List.range' 14178 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14178 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14178_17365 partners14178_17371)
      (checked_append 17381 10 20
        partners14178_17381
        (checked_append 17391 10 10 partners14178_17391 partners14178_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14178_17411 partners14178_17421)
      (checked_append 17431 10 19
        partners14178_17431
        (checked_append 17441 10 9 partners14178_17441 partners14178_17451)))))

theorem coverRun14178 : (List.range' 14178 1).all checkCoverage=true :=
  cornerCoverage14178
set_option maxRecDepth 20000 in
theorem coverRun14179 : (List.range' 14179 2).all checkCoverage=true := indexed_coverage_range 14179 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14181_17365 : (List.range' 17365 6).all (neighborCheck 14181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14181_17371 : (List.range' 17371 10).all (neighborCheck 14181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14181_17381 : (List.range' 17381 10).all (neighborCheck 14181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14181_17391 : (List.range' 17391 10).all (neighborCheck 14181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14181_17401 : (List.range' 17401 10).all (neighborCheck 14181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14181_17411 : (List.range' 17411 10).all (neighborCheck 14181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14181_17421 : (List.range' 17421 10).all (neighborCheck 14181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14181_17431 : (List.range' 17431 10).all (neighborCheck 14181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14181_17441 : (List.range' 17441 10).all (neighborCheck 14181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14181_17451 : (List.range' 17451 9).all (neighborCheck 14181)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14181 : (List.range' 14181 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14181 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14181_17365 partners14181_17371)
      (checked_append 17381 10 20
        partners14181_17381
        (checked_append 17391 10 10 partners14181_17391 partners14181_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14181_17411 partners14181_17421)
      (checked_append 17431 10 19
        partners14181_17431
        (checked_append 17441 10 9 partners14181_17441 partners14181_17451)))))

theorem coverRun14181 : (List.range' 14181 1).all checkCoverage=true :=
  cornerCoverage14181
set_option maxRecDepth 20000 in
theorem coverRun14182 : (List.range' 14182 2).all checkCoverage=true := indexed_coverage_range 14182 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14184_17365 : (List.range' 17365 6).all (neighborCheck 14184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14184_17371 : (List.range' 17371 10).all (neighborCheck 14184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14184_17381 : (List.range' 17381 10).all (neighborCheck 14184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14184_17391 : (List.range' 17391 10).all (neighborCheck 14184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14184_17401 : (List.range' 17401 10).all (neighborCheck 14184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14184_17411 : (List.range' 17411 10).all (neighborCheck 14184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14184_17421 : (List.range' 17421 10).all (neighborCheck 14184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14184_17431 : (List.range' 17431 10).all (neighborCheck 14184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14184_17441 : (List.range' 17441 10).all (neighborCheck 14184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14184_17451 : (List.range' 17451 9).all (neighborCheck 14184)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14184 : (List.range' 14184 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14184 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14184_17365 partners14184_17371)
      (checked_append 17381 10 20
        partners14184_17381
        (checked_append 17391 10 10 partners14184_17391 partners14184_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14184_17411 partners14184_17421)
      (checked_append 17431 10 19
        partners14184_17431
        (checked_append 17441 10 9 partners14184_17441 partners14184_17451)))))

theorem coverRun14184 : (List.range' 14184 1).all checkCoverage=true :=
  cornerCoverage14184
set_option maxRecDepth 20000 in
theorem coverRun14185 : (List.range' 14185 2).all checkCoverage=true := indexed_coverage_range 14185 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14187_17365 : (List.range' 17365 6).all (neighborCheck 14187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14187_17371 : (List.range' 17371 10).all (neighborCheck 14187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14187_17381 : (List.range' 17381 10).all (neighborCheck 14187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14187_17391 : (List.range' 17391 10).all (neighborCheck 14187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14187_17401 : (List.range' 17401 10).all (neighborCheck 14187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14187_17411 : (List.range' 17411 10).all (neighborCheck 14187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14187_17421 : (List.range' 17421 10).all (neighborCheck 14187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14187_17431 : (List.range' 17431 10).all (neighborCheck 14187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14187_17441 : (List.range' 17441 10).all (neighborCheck 14187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14187_17451 : (List.range' 17451 9).all (neighborCheck 14187)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14187 : (List.range' 14187 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14187 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14187_17365 partners14187_17371)
      (checked_append 17381 10 20
        partners14187_17381
        (checked_append 17391 10 10 partners14187_17391 partners14187_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14187_17411 partners14187_17421)
      (checked_append 17431 10 19
        partners14187_17431
        (checked_append 17441 10 9 partners14187_17441 partners14187_17451)))))

theorem coverRun14187 : (List.range' 14187 1).all checkCoverage=true :=
  cornerCoverage14187
set_option maxRecDepth 20000 in
theorem coverRun14188 : (List.range' 14188 2).all checkCoverage=true := indexed_coverage_range 14188 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar26_0 (a : Nat) (lo : 14040≤a) (hi : a<14190) : checkCoverage a=true := by
  by_cases s14157 : a<14157
  ·
    by_cases s14120 : a<14120
    ·
      by_cases s14072 : a<14072
      ·
        by_cases s14056 : a<14056
        ·
          exact List.all_eq_true.mp coverRun14040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14088 : a<14088
        ·
          exact List.all_eq_true.mp coverRun14072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14104 : a<14104
          ·
            exact List.all_eq_true.mp coverRun14088 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun14104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14137 : a<14137
      ·
        by_cases s14121 : a<14121
        ·
          exact List.all_eq_true.mp coverRun14120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14121 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14140 : a<14140
        ·
          exact List.all_eq_true.mp coverRun14137 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14141 : a<14141
          ·
            exact List.all_eq_true.mp coverRun14140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun14141 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14182 : a<14182
    ·
      by_cases s14178 : a<14178
      ·
        by_cases s14173 : a<14173
        ·
          exact List.all_eq_true.mp coverRun14157 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14173 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14179 : a<14179
        ·
          exact List.all_eq_true.mp coverRun14178 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14181 : a<14181
          ·
            exact List.all_eq_true.mp coverRun14179 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun14181 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14185 : a<14185
      ·
        by_cases s14184 : a<14184
        ·
          exact List.all_eq_true.mp coverRun14182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14184 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14187 : a<14187
        ·
          exact List.all_eq_true.mp coverRun14185 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s14188 : a<14188
          ·
            exact List.all_eq_true.mp coverRun14187 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun14188 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
