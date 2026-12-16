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
theorem coverRun14940 : (List.range' 14940 16).all checkCoverage=true := indexed_coverage_range 14940 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14956 : (List.range' 14956 5).all checkCoverage=true := indexed_coverage_range 14956 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14961_17365 : (List.range' 17365 6).all (neighborCheck 14961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14961_17371 : (List.range' 17371 10).all (neighborCheck 14961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14961_17381 : (List.range' 17381 10).all (neighborCheck 14961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14961_17391 : (List.range' 17391 10).all (neighborCheck 14961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14961_17401 : (List.range' 17401 10).all (neighborCheck 14961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14961_17411 : (List.range' 17411 10).all (neighborCheck 14961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14961_17421 : (List.range' 17421 10).all (neighborCheck 14961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14961_17431 : (List.range' 17431 10).all (neighborCheck 14961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14961_17441 : (List.range' 17441 10).all (neighborCheck 14961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14961_17451 : (List.range' 17451 9).all (neighborCheck 14961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14961 : (List.range' 14961 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14961 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14961_17365 partners14961_17371)
      (checked_append 17381 10 20
        partners14961_17381
        (checked_append 17391 10 10 partners14961_17391 partners14961_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14961_17411 partners14961_17421)
      (checked_append 17431 10 19
        partners14961_17431
        (checked_append 17441 10 9 partners14961_17441 partners14961_17451)))))

theorem coverRun14961 : (List.range' 14961 1).all checkCoverage=true :=
  cornerCoverage14961
set_option maxRecDepth 20000 in
theorem coverRun14962 : (List.range' 14962 2).all checkCoverage=true := indexed_coverage_range 14962 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14964_17365 : (List.range' 17365 6).all (neighborCheck 14964)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14964_17371 : (List.range' 17371 10).all (neighborCheck 14964)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14964_17381 : (List.range' 17381 10).all (neighborCheck 14964)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14964_17391 : (List.range' 17391 10).all (neighborCheck 14964)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14964_17401 : (List.range' 17401 10).all (neighborCheck 14964)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14964_17411 : (List.range' 17411 10).all (neighborCheck 14964)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14964_17421 : (List.range' 17421 10).all (neighborCheck 14964)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14964_17431 : (List.range' 17431 10).all (neighborCheck 14964)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14964_17441 : (List.range' 17441 10).all (neighborCheck 14964)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14964_17451 : (List.range' 17451 9).all (neighborCheck 14964)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14964 : (List.range' 14964 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14964 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14964_17365 partners14964_17371)
      (checked_append 17381 10 20
        partners14964_17381
        (checked_append 17391 10 10 partners14964_17391 partners14964_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14964_17411 partners14964_17421)
      (checked_append 17431 10 19
        partners14964_17431
        (checked_append 17441 10 9 partners14964_17441 partners14964_17451)))))

theorem coverRun14964 : (List.range' 14964 1).all checkCoverage=true :=
  cornerCoverage14964
set_option maxRecDepth 20000 in
theorem coverRun14965 : (List.range' 14965 2).all checkCoverage=true := indexed_coverage_range 14965 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14967_17365 : (List.range' 17365 6).all (neighborCheck 14967)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14967_17371 : (List.range' 17371 10).all (neighborCheck 14967)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14967_17381 : (List.range' 17381 10).all (neighborCheck 14967)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14967_17391 : (List.range' 17391 10).all (neighborCheck 14967)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14967_17401 : (List.range' 17401 10).all (neighborCheck 14967)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14967_17411 : (List.range' 17411 10).all (neighborCheck 14967)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14967_17421 : (List.range' 17421 10).all (neighborCheck 14967)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14967_17431 : (List.range' 17431 10).all (neighborCheck 14967)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14967_17441 : (List.range' 17441 10).all (neighborCheck 14967)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14967_17451 : (List.range' 17451 9).all (neighborCheck 14967)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14967 : (List.range' 14967 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14967 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14967_17365 partners14967_17371)
      (checked_append 17381 10 20
        partners14967_17381
        (checked_append 17391 10 10 partners14967_17391 partners14967_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14967_17411 partners14967_17421)
      (checked_append 17431 10 19
        partners14967_17431
        (checked_append 17441 10 9 partners14967_17441 partners14967_17451)))))

theorem coverRun14967 : (List.range' 14967 1).all checkCoverage=true :=
  cornerCoverage14967
set_option maxRecDepth 20000 in
theorem coverRun14968 : (List.range' 14968 2).all checkCoverage=true := indexed_coverage_range 14968 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14970_17365 : (List.range' 17365 6).all (neighborCheck 14970)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14970_17371 : (List.range' 17371 10).all (neighborCheck 14970)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14970_17381 : (List.range' 17381 10).all (neighborCheck 14970)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14970_17391 : (List.range' 17391 10).all (neighborCheck 14970)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14970_17401 : (List.range' 17401 10).all (neighborCheck 14970)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14970_17411 : (List.range' 17411 10).all (neighborCheck 14970)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14970_17421 : (List.range' 17421 10).all (neighborCheck 14970)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14970_17431 : (List.range' 17431 10).all (neighborCheck 14970)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14970_17441 : (List.range' 17441 10).all (neighborCheck 14970)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14970_17451 : (List.range' 17451 9).all (neighborCheck 14970)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14970 : (List.range' 14970 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14970 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14970_17365 partners14970_17371)
      (checked_append 17381 10 20
        partners14970_17381
        (checked_append 17391 10 10 partners14970_17391 partners14970_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14970_17411 partners14970_17421)
      (checked_append 17431 10 19
        partners14970_17431
        (checked_append 17441 10 9 partners14970_17441 partners14970_17451)))))

theorem coverRun14970 : (List.range' 14970 1).all checkCoverage=true :=
  cornerCoverage14970
set_option maxRecDepth 20000 in
theorem coverRun14971 : (List.range' 14971 2).all checkCoverage=true := indexed_coverage_range 14971 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14973_17365 : (List.range' 17365 6).all (neighborCheck 14973)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14973_17371 : (List.range' 17371 10).all (neighborCheck 14973)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14973_17381 : (List.range' 17381 10).all (neighborCheck 14973)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14973_17391 : (List.range' 17391 10).all (neighborCheck 14973)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14973_17401 : (List.range' 17401 10).all (neighborCheck 14973)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14973_17411 : (List.range' 17411 10).all (neighborCheck 14973)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14973_17421 : (List.range' 17421 10).all (neighborCheck 14973)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14973_17431 : (List.range' 17431 10).all (neighborCheck 14973)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14973_17441 : (List.range' 17441 10).all (neighborCheck 14973)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14973_17451 : (List.range' 17451 9).all (neighborCheck 14973)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14973 : (List.range' 14973 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14973 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14973_17365 partners14973_17371)
      (checked_append 17381 10 20
        partners14973_17381
        (checked_append 17391 10 10 partners14973_17391 partners14973_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14973_17411 partners14973_17421)
      (checked_append 17431 10 19
        partners14973_17431
        (checked_append 17441 10 9 partners14973_17441 partners14973_17451)))))

theorem coverRun14973 : (List.range' 14973 1).all checkCoverage=true :=
  cornerCoverage14973
set_option maxRecDepth 20000 in
theorem coverRun14974 : (List.range' 14974 2).all checkCoverage=true := indexed_coverage_range 14974 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14976_17365 : (List.range' 17365 6).all (neighborCheck 14976)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14976_17371 : (List.range' 17371 10).all (neighborCheck 14976)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14976_17381 : (List.range' 17381 10).all (neighborCheck 14976)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14976_17391 : (List.range' 17391 10).all (neighborCheck 14976)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14976_17401 : (List.range' 17401 10).all (neighborCheck 14976)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14976_17411 : (List.range' 17411 10).all (neighborCheck 14976)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14976_17421 : (List.range' 17421 10).all (neighborCheck 14976)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14976_17431 : (List.range' 17431 10).all (neighborCheck 14976)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14976_17441 : (List.range' 17441 10).all (neighborCheck 14976)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14976_17451 : (List.range' 17451 9).all (neighborCheck 14976)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14976 : (List.range' 14976 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14976 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14976_17365 partners14976_17371)
      (checked_append 17381 10 20
        partners14976_17381
        (checked_append 17391 10 10 partners14976_17391 partners14976_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14976_17411 partners14976_17421)
      (checked_append 17431 10 19
        partners14976_17431
        (checked_append 17441 10 9 partners14976_17441 partners14976_17451)))))

theorem coverRun14976 : (List.range' 14976 1).all checkCoverage=true :=
  cornerCoverage14976
set_option maxRecDepth 20000 in
theorem coverRun14977 : (List.range' 14977 2).all checkCoverage=true := indexed_coverage_range 14977 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar27_2 (a : Nat) (lo : 14940≤a) (hi : a<14979) : checkCoverage a=true := by
  by_cases s14968 : a<14968
  ·
    by_cases s14962 : a<14962
    ·
      by_cases s14956 : a<14956
      ·
        exact List.all_eq_true.mp coverRun14940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14961 : a<14961
        ·
          exact List.all_eq_true.mp coverRun14956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14961 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14965 : a<14965
      ·
        by_cases s14964 : a<14964
        ·
          exact List.all_eq_true.mp coverRun14962 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14964 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14967 : a<14967
        ·
          exact List.all_eq_true.mp coverRun14965 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14967 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14973 : a<14973
    ·
      by_cases s14970 : a<14970
      ·
        exact List.all_eq_true.mp coverRun14968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14971 : a<14971
        ·
          exact List.all_eq_true.mp coverRun14970 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14971 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14976 : a<14976
      ·
        by_cases s14974 : a<14974
        ·
          exact List.all_eq_true.mp coverRun14973 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14974 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14977 : a<14977
        ·
          exact List.all_eq_true.mp coverRun14976 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14977 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
