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
private theorem partners14979_17365 : (List.range' 17365 6).all (neighborCheck 14979)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14979_17371 : (List.range' 17371 10).all (neighborCheck 14979)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14979_17381 : (List.range' 17381 10).all (neighborCheck 14979)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14979_17391 : (List.range' 17391 10).all (neighborCheck 14979)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14979_17401 : (List.range' 17401 10).all (neighborCheck 14979)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14979_17411 : (List.range' 17411 10).all (neighborCheck 14979)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14979_17421 : (List.range' 17421 10).all (neighborCheck 14979)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14979_17431 : (List.range' 17431 10).all (neighborCheck 14979)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14979_17441 : (List.range' 17441 10).all (neighborCheck 14979)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14979_17451 : (List.range' 17451 9).all (neighborCheck 14979)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14979 : (List.range' 14979 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14979 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14979_17365 partners14979_17371)
      (checked_append 17381 10 20
        partners14979_17381
        (checked_append 17391 10 10 partners14979_17391 partners14979_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14979_17411 partners14979_17421)
      (checked_append 17431 10 19
        partners14979_17431
        (checked_append 17441 10 9 partners14979_17441 partners14979_17451)))))

theorem coverRun14979 : (List.range' 14979 1).all checkCoverage=true :=
  cornerCoverage14979
set_option maxRecDepth 20000 in
theorem coverRun14980 : (List.range' 14980 2).all checkCoverage=true := indexed_coverage_range 14980 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14982_17365 : (List.range' 17365 6).all (neighborCheck 14982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14982_17371 : (List.range' 17371 10).all (neighborCheck 14982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14982_17381 : (List.range' 17381 10).all (neighborCheck 14982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14982_17391 : (List.range' 17391 10).all (neighborCheck 14982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14982_17401 : (List.range' 17401 10).all (neighborCheck 14982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14982_17411 : (List.range' 17411 10).all (neighborCheck 14982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14982_17421 : (List.range' 17421 10).all (neighborCheck 14982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14982_17431 : (List.range' 17431 10).all (neighborCheck 14982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14982_17441 : (List.range' 17441 10).all (neighborCheck 14982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14982_17451 : (List.range' 17451 9).all (neighborCheck 14982)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14982 : (List.range' 14982 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14982 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14982_17365 partners14982_17371)
      (checked_append 17381 10 20
        partners14982_17381
        (checked_append 17391 10 10 partners14982_17391 partners14982_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14982_17411 partners14982_17421)
      (checked_append 17431 10 19
        partners14982_17431
        (checked_append 17441 10 9 partners14982_17441 partners14982_17451)))))

theorem coverRun14982 : (List.range' 14982 1).all checkCoverage=true :=
  cornerCoverage14982
set_option maxRecDepth 20000 in
theorem coverRun14983 : (List.range' 14983 2).all checkCoverage=true := indexed_coverage_range 14983 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14985_17365 : (List.range' 17365 6).all (neighborCheck 14985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14985_17371 : (List.range' 17371 10).all (neighborCheck 14985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14985_17381 : (List.range' 17381 10).all (neighborCheck 14985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14985_17391 : (List.range' 17391 10).all (neighborCheck 14985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14985_17401 : (List.range' 17401 10).all (neighborCheck 14985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14985_17411 : (List.range' 17411 10).all (neighborCheck 14985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14985_17421 : (List.range' 17421 10).all (neighborCheck 14985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14985_17431 : (List.range' 17431 10).all (neighborCheck 14985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14985_17441 : (List.range' 17441 10).all (neighborCheck 14985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14985_17451 : (List.range' 17451 9).all (neighborCheck 14985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14985 : (List.range' 14985 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14985 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14985_17365 partners14985_17371)
      (checked_append 17381 10 20
        partners14985_17381
        (checked_append 17391 10 10 partners14985_17391 partners14985_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14985_17411 partners14985_17421)
      (checked_append 17431 10 19
        partners14985_17431
        (checked_append 17441 10 9 partners14985_17441 partners14985_17451)))))

theorem coverRun14985 : (List.range' 14985 1).all checkCoverage=true :=
  cornerCoverage14985
set_option maxRecDepth 20000 in
theorem coverRun14986 : (List.range' 14986 2).all checkCoverage=true := indexed_coverage_range 14986 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14988_17365 : (List.range' 17365 6).all (neighborCheck 14988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14988_17371 : (List.range' 17371 10).all (neighborCheck 14988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14988_17381 : (List.range' 17381 10).all (neighborCheck 14988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14988_17391 : (List.range' 17391 10).all (neighborCheck 14988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14988_17401 : (List.range' 17401 10).all (neighborCheck 14988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14988_17411 : (List.range' 17411 10).all (neighborCheck 14988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14988_17421 : (List.range' 17421 10).all (neighborCheck 14988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14988_17431 : (List.range' 17431 10).all (neighborCheck 14988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14988_17441 : (List.range' 17441 10).all (neighborCheck 14988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14988_17451 : (List.range' 17451 9).all (neighborCheck 14988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14988 : (List.range' 14988 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14988 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14988_17365 partners14988_17371)
      (checked_append 17381 10 20
        partners14988_17381
        (checked_append 17391 10 10 partners14988_17391 partners14988_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14988_17411 partners14988_17421)
      (checked_append 17431 10 19
        partners14988_17431
        (checked_append 17441 10 9 partners14988_17441 partners14988_17451)))))

theorem coverRun14988 : (List.range' 14988 1).all checkCoverage=true :=
  cornerCoverage14988
set_option maxRecDepth 20000 in
theorem coverRun14989 : (List.range' 14989 2).all checkCoverage=true := indexed_coverage_range 14989 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14991_17365 : (List.range' 17365 6).all (neighborCheck 14991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14991_17371 : (List.range' 17371 10).all (neighborCheck 14991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14991_17381 : (List.range' 17381 10).all (neighborCheck 14991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14991_17391 : (List.range' 17391 10).all (neighborCheck 14991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14991_17401 : (List.range' 17401 10).all (neighborCheck 14991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14991_17411 : (List.range' 17411 10).all (neighborCheck 14991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14991_17421 : (List.range' 17421 10).all (neighborCheck 14991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14991_17431 : (List.range' 17431 10).all (neighborCheck 14991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14991_17441 : (List.range' 17441 10).all (neighborCheck 14991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14991_17451 : (List.range' 17451 9).all (neighborCheck 14991)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14991 : (List.range' 14991 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14991 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14991_17365 partners14991_17371)
      (checked_append 17381 10 20
        partners14991_17381
        (checked_append 17391 10 10 partners14991_17391 partners14991_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14991_17411 partners14991_17421)
      (checked_append 17431 10 19
        partners14991_17431
        (checked_append 17441 10 9 partners14991_17441 partners14991_17451)))))

theorem coverRun14991 : (List.range' 14991 1).all checkCoverage=true :=
  cornerCoverage14991
set_option maxRecDepth 20000 in
theorem coverRun14992 : (List.range' 14992 2).all checkCoverage=true := indexed_coverage_range 14992 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14994_17365 : (List.range' 17365 6).all (neighborCheck 14994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14994_17371 : (List.range' 17371 10).all (neighborCheck 14994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14994_17381 : (List.range' 17381 10).all (neighborCheck 14994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14994_17391 : (List.range' 17391 10).all (neighborCheck 14994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14994_17401 : (List.range' 17401 10).all (neighborCheck 14994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14994_17411 : (List.range' 17411 10).all (neighborCheck 14994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14994_17421 : (List.range' 17421 10).all (neighborCheck 14994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14994_17431 : (List.range' 17431 10).all (neighborCheck 14994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14994_17441 : (List.range' 17441 10).all (neighborCheck 14994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14994_17451 : (List.range' 17451 9).all (neighborCheck 14994)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14994 : (List.range' 14994 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14994 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14994_17365 partners14994_17371)
      (checked_append 17381 10 20
        partners14994_17381
        (checked_append 17391 10 10 partners14994_17391 partners14994_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14994_17411 partners14994_17421)
      (checked_append 17431 10 19
        partners14994_17431
        (checked_append 17441 10 9 partners14994_17441 partners14994_17451)))))

theorem coverRun14994 : (List.range' 14994 1).all checkCoverage=true :=
  cornerCoverage14994
set_option maxRecDepth 20000 in
theorem coverRun14995 : (List.range' 14995 2).all checkCoverage=true := indexed_coverage_range 14995 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar27_3 (a : Nat) (lo : 14979≤a) (hi : a<14997) : checkCoverage a=true := by
  by_cases s14988 : a<14988
  ·
    by_cases s14983 : a<14983
    ·
      by_cases s14980 : a<14980
      ·
        exact List.all_eq_true.mp coverRun14979 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14982 : a<14982
        ·
          exact List.all_eq_true.mp coverRun14980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14982 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14985 : a<14985
      ·
        exact List.all_eq_true.mp coverRun14983 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14986 : a<14986
        ·
          exact List.all_eq_true.mp coverRun14985 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14986 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14992 : a<14992
    ·
      by_cases s14989 : a<14989
      ·
        exact List.all_eq_true.mp coverRun14988 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14991 : a<14991
        ·
          exact List.all_eq_true.mp coverRun14989 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14991 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14994 : a<14994
      ·
        exact List.all_eq_true.mp coverRun14992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14995 : a<14995
        ·
          exact List.all_eq_true.mp coverRun14994 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14995 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
