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
private theorem partners13320_17365 : (List.range' 17365 6).all (neighborCheck 13320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13320_17371 : (List.range' 17371 10).all (neighborCheck 13320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13320_17381 : (List.range' 17381 10).all (neighborCheck 13320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13320_17391 : (List.range' 17391 10).all (neighborCheck 13320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13320_17401 : (List.range' 17401 10).all (neighborCheck 13320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13320_17411 : (List.range' 17411 10).all (neighborCheck 13320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13320_17421 : (List.range' 17421 10).all (neighborCheck 13320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13320_17431 : (List.range' 17431 10).all (neighborCheck 13320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13320_17441 : (List.range' 17441 10).all (neighborCheck 13320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13320_17451 : (List.range' 17451 9).all (neighborCheck 13320)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13320 : (List.range' 13320 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13320 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13320_17365 partners13320_17371)
      (checked_append 17381 10 20
        partners13320_17381
        (checked_append 17391 10 10 partners13320_17391 partners13320_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13320_17411 partners13320_17421)
      (checked_append 17431 10 19
        partners13320_17431
        (checked_append 17441 10 9 partners13320_17441 partners13320_17451)))))

theorem coverRun13320 : (List.range' 13320 1).all checkCoverage=true :=
  cornerCoverage13320
set_option maxRecDepth 20000 in
theorem coverRun13321 : (List.range' 13321 2).all checkCoverage=true := indexed_coverage_range 13321 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13323_17365 : (List.range' 17365 6).all (neighborCheck 13323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13323_17371 : (List.range' 17371 10).all (neighborCheck 13323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13323_17381 : (List.range' 17381 10).all (neighborCheck 13323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13323_17391 : (List.range' 17391 10).all (neighborCheck 13323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13323_17401 : (List.range' 17401 10).all (neighborCheck 13323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13323_17411 : (List.range' 17411 10).all (neighborCheck 13323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13323_17421 : (List.range' 17421 10).all (neighborCheck 13323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13323_17431 : (List.range' 17431 10).all (neighborCheck 13323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13323_17441 : (List.range' 17441 10).all (neighborCheck 13323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13323_17451 : (List.range' 17451 9).all (neighborCheck 13323)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13323 : (List.range' 13323 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13323 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13323_17365 partners13323_17371)
      (checked_append 17381 10 20
        partners13323_17381
        (checked_append 17391 10 10 partners13323_17391 partners13323_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13323_17411 partners13323_17421)
      (checked_append 17431 10 19
        partners13323_17431
        (checked_append 17441 10 9 partners13323_17441 partners13323_17451)))))

theorem coverRun13323 : (List.range' 13323 1).all checkCoverage=true :=
  cornerCoverage13323
set_option maxRecDepth 20000 in
theorem coverRun13324 : (List.range' 13324 2).all checkCoverage=true := indexed_coverage_range 13324 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13326_17365 : (List.range' 17365 6).all (neighborCheck 13326)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13326_17371 : (List.range' 17371 10).all (neighborCheck 13326)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13326_17381 : (List.range' 17381 10).all (neighborCheck 13326)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13326_17391 : (List.range' 17391 10).all (neighborCheck 13326)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13326_17401 : (List.range' 17401 10).all (neighborCheck 13326)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13326_17411 : (List.range' 17411 10).all (neighborCheck 13326)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13326_17421 : (List.range' 17421 10).all (neighborCheck 13326)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13326_17431 : (List.range' 17431 10).all (neighborCheck 13326)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13326_17441 : (List.range' 17441 10).all (neighborCheck 13326)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13326_17451 : (List.range' 17451 9).all (neighborCheck 13326)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13326 : (List.range' 13326 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13326 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13326_17365 partners13326_17371)
      (checked_append 17381 10 20
        partners13326_17381
        (checked_append 17391 10 10 partners13326_17391 partners13326_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13326_17411 partners13326_17421)
      (checked_append 17431 10 19
        partners13326_17431
        (checked_append 17441 10 9 partners13326_17441 partners13326_17451)))))

theorem coverRun13326 : (List.range' 13326 1).all checkCoverage=true :=
  cornerCoverage13326
set_option maxRecDepth 20000 in
theorem coverRun13327 : (List.range' 13327 2).all checkCoverage=true := indexed_coverage_range 13327 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13329_17365 : (List.range' 17365 6).all (neighborCheck 13329)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13329_17371 : (List.range' 17371 10).all (neighborCheck 13329)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13329_17381 : (List.range' 17381 10).all (neighborCheck 13329)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13329_17391 : (List.range' 17391 10).all (neighborCheck 13329)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13329_17401 : (List.range' 17401 10).all (neighborCheck 13329)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13329_17411 : (List.range' 17411 10).all (neighborCheck 13329)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13329_17421 : (List.range' 17421 10).all (neighborCheck 13329)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13329_17431 : (List.range' 17431 10).all (neighborCheck 13329)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13329_17441 : (List.range' 17441 10).all (neighborCheck 13329)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13329_17451 : (List.range' 17451 9).all (neighborCheck 13329)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13329 : (List.range' 13329 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13329 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13329_17365 partners13329_17371)
      (checked_append 17381 10 20
        partners13329_17381
        (checked_append 17391 10 10 partners13329_17391 partners13329_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13329_17411 partners13329_17421)
      (checked_append 17431 10 19
        partners13329_17431
        (checked_append 17441 10 9 partners13329_17441 partners13329_17451)))))

theorem coverRun13329 : (List.range' 13329 1).all checkCoverage=true :=
  cornerCoverage13329
set_option maxRecDepth 20000 in
theorem coverRun13330 : (List.range' 13330 2).all checkCoverage=true := indexed_coverage_range 13330 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13332_17365 : (List.range' 17365 6).all (neighborCheck 13332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13332_17371 : (List.range' 17371 10).all (neighborCheck 13332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13332_17381 : (List.range' 17381 10).all (neighborCheck 13332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13332_17391 : (List.range' 17391 10).all (neighborCheck 13332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13332_17401 : (List.range' 17401 10).all (neighborCheck 13332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13332_17411 : (List.range' 17411 10).all (neighborCheck 13332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13332_17421 : (List.range' 17421 10).all (neighborCheck 13332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13332_17431 : (List.range' 17431 10).all (neighborCheck 13332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13332_17441 : (List.range' 17441 10).all (neighborCheck 13332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13332_17451 : (List.range' 17451 9).all (neighborCheck 13332)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13332 : (List.range' 13332 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13332 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13332_17365 partners13332_17371)
      (checked_append 17381 10 20
        partners13332_17381
        (checked_append 17391 10 10 partners13332_17391 partners13332_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13332_17411 partners13332_17421)
      (checked_append 17431 10 19
        partners13332_17431
        (checked_append 17441 10 9 partners13332_17441 partners13332_17451)))))

theorem coverRun13332 : (List.range' 13332 1).all checkCoverage=true :=
  cornerCoverage13332
set_option maxRecDepth 20000 in
theorem coverRun13333 : (List.range' 13333 2).all checkCoverage=true := indexed_coverage_range 13333 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13335_17365 : (List.range' 17365 6).all (neighborCheck 13335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13335_17371 : (List.range' 17371 10).all (neighborCheck 13335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13335_17381 : (List.range' 17381 10).all (neighborCheck 13335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13335_17391 : (List.range' 17391 10).all (neighborCheck 13335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13335_17401 : (List.range' 17401 10).all (neighborCheck 13335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13335_17411 : (List.range' 17411 10).all (neighborCheck 13335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13335_17421 : (List.range' 17421 10).all (neighborCheck 13335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13335_17431 : (List.range' 17431 10).all (neighborCheck 13335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13335_17441 : (List.range' 17441 10).all (neighborCheck 13335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13335_17451 : (List.range' 17451 9).all (neighborCheck 13335)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13335 : (List.range' 13335 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13335 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13335_17365 partners13335_17371)
      (checked_append 17381 10 20
        partners13335_17381
        (checked_append 17391 10 10 partners13335_17391 partners13335_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13335_17411 partners13335_17421)
      (checked_append 17431 10 19
        partners13335_17431
        (checked_append 17441 10 9 partners13335_17441 partners13335_17451)))))

theorem coverRun13335 : (List.range' 13335 1).all checkCoverage=true :=
  cornerCoverage13335
set_option maxRecDepth 20000 in
theorem coverRun13336 : (List.range' 13336 2).all checkCoverage=true := indexed_coverage_range 13336 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar24_2 (a : Nat) (lo : 13320≤a) (hi : a<13338) : checkCoverage a=true := by
  by_cases s13329 : a<13329
  ·
    by_cases s13324 : a<13324
    ·
      by_cases s13321 : a<13321
      ·
        exact List.all_eq_true.mp coverRun13320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13323 : a<13323
        ·
          exact List.all_eq_true.mp coverRun13321 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13323 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13326 : a<13326
      ·
        exact List.all_eq_true.mp coverRun13324 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13327 : a<13327
        ·
          exact List.all_eq_true.mp coverRun13326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13327 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13333 : a<13333
    ·
      by_cases s13330 : a<13330
      ·
        exact List.all_eq_true.mp coverRun13329 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13332 : a<13332
        ·
          exact List.all_eq_true.mp coverRun13330 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13332 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13335 : a<13335
      ·
        exact List.all_eq_true.mp coverRun13333 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13336 : a<13336
        ·
          exact List.all_eq_true.mp coverRun13335 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
