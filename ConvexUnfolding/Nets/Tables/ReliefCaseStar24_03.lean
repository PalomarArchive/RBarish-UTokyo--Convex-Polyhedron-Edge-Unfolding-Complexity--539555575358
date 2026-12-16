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
private theorem partners13338_17365 : (List.range' 17365 6).all (neighborCheck 13338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13338_17371 : (List.range' 17371 10).all (neighborCheck 13338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13338_17381 : (List.range' 17381 10).all (neighborCheck 13338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13338_17391 : (List.range' 17391 10).all (neighborCheck 13338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13338_17401 : (List.range' 17401 10).all (neighborCheck 13338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13338_17411 : (List.range' 17411 10).all (neighborCheck 13338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13338_17421 : (List.range' 17421 10).all (neighborCheck 13338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13338_17431 : (List.range' 17431 10).all (neighborCheck 13338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13338_17441 : (List.range' 17441 10).all (neighborCheck 13338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13338_17451 : (List.range' 17451 9).all (neighborCheck 13338)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13338 : (List.range' 13338 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13338 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13338_17365 partners13338_17371)
      (checked_append 17381 10 20
        partners13338_17381
        (checked_append 17391 10 10 partners13338_17391 partners13338_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13338_17411 partners13338_17421)
      (checked_append 17431 10 19
        partners13338_17431
        (checked_append 17441 10 9 partners13338_17441 partners13338_17451)))))

theorem coverRun13338 : (List.range' 13338 1).all checkCoverage=true :=
  cornerCoverage13338
set_option maxRecDepth 20000 in
theorem coverRun13339 : (List.range' 13339 2).all checkCoverage=true := indexed_coverage_range 13339 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13341_17365 : (List.range' 17365 6).all (neighborCheck 13341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13341_17371 : (List.range' 17371 10).all (neighborCheck 13341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13341_17381 : (List.range' 17381 10).all (neighborCheck 13341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13341_17391 : (List.range' 17391 10).all (neighborCheck 13341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13341_17401 : (List.range' 17401 10).all (neighborCheck 13341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13341_17411 : (List.range' 17411 10).all (neighborCheck 13341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13341_17421 : (List.range' 17421 10).all (neighborCheck 13341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13341_17431 : (List.range' 17431 10).all (neighborCheck 13341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13341_17441 : (List.range' 17441 10).all (neighborCheck 13341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13341_17451 : (List.range' 17451 9).all (neighborCheck 13341)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13341 : (List.range' 13341 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13341 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13341_17365 partners13341_17371)
      (checked_append 17381 10 20
        partners13341_17381
        (checked_append 17391 10 10 partners13341_17391 partners13341_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13341_17411 partners13341_17421)
      (checked_append 17431 10 19
        partners13341_17431
        (checked_append 17441 10 9 partners13341_17441 partners13341_17451)))))

theorem coverRun13341 : (List.range' 13341 1).all checkCoverage=true :=
  cornerCoverage13341
set_option maxRecDepth 20000 in
theorem coverRun13342 : (List.range' 13342 2).all checkCoverage=true := indexed_coverage_range 13342 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13344_17365 : (List.range' 17365 6).all (neighborCheck 13344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13344_17371 : (List.range' 17371 10).all (neighborCheck 13344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13344_17381 : (List.range' 17381 10).all (neighborCheck 13344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13344_17391 : (List.range' 17391 10).all (neighborCheck 13344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13344_17401 : (List.range' 17401 10).all (neighborCheck 13344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13344_17411 : (List.range' 17411 10).all (neighborCheck 13344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13344_17421 : (List.range' 17421 10).all (neighborCheck 13344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13344_17431 : (List.range' 17431 10).all (neighborCheck 13344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13344_17441 : (List.range' 17441 10).all (neighborCheck 13344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13344_17451 : (List.range' 17451 9).all (neighborCheck 13344)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13344 : (List.range' 13344 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13344 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13344_17365 partners13344_17371)
      (checked_append 17381 10 20
        partners13344_17381
        (checked_append 17391 10 10 partners13344_17391 partners13344_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13344_17411 partners13344_17421)
      (checked_append 17431 10 19
        partners13344_17431
        (checked_append 17441 10 9 partners13344_17441 partners13344_17451)))))

theorem coverRun13344 : (List.range' 13344 1).all checkCoverage=true :=
  cornerCoverage13344
set_option maxRecDepth 20000 in
theorem coverRun13345 : (List.range' 13345 2).all checkCoverage=true := indexed_coverage_range 13345 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13347_17365 : (List.range' 17365 6).all (neighborCheck 13347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13347_17371 : (List.range' 17371 10).all (neighborCheck 13347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13347_17381 : (List.range' 17381 10).all (neighborCheck 13347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13347_17391 : (List.range' 17391 10).all (neighborCheck 13347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13347_17401 : (List.range' 17401 10).all (neighborCheck 13347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13347_17411 : (List.range' 17411 10).all (neighborCheck 13347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13347_17421 : (List.range' 17421 10).all (neighborCheck 13347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13347_17431 : (List.range' 17431 10).all (neighborCheck 13347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13347_17441 : (List.range' 17441 10).all (neighborCheck 13347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13347_17451 : (List.range' 17451 9).all (neighborCheck 13347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13347 : (List.range' 13347 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13347 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13347_17365 partners13347_17371)
      (checked_append 17381 10 20
        partners13347_17381
        (checked_append 17391 10 10 partners13347_17391 partners13347_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13347_17411 partners13347_17421)
      (checked_append 17431 10 19
        partners13347_17431
        (checked_append 17441 10 9 partners13347_17441 partners13347_17451)))))

theorem coverRun13347 : (List.range' 13347 1).all checkCoverage=true :=
  cornerCoverage13347
set_option maxRecDepth 20000 in
theorem coverRun13348 : (List.range' 13348 2).all checkCoverage=true := indexed_coverage_range 13348 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13350_17365 : (List.range' 17365 6).all (neighborCheck 13350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13350_17371 : (List.range' 17371 10).all (neighborCheck 13350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13350_17381 : (List.range' 17381 10).all (neighborCheck 13350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13350_17391 : (List.range' 17391 10).all (neighborCheck 13350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13350_17401 : (List.range' 17401 10).all (neighborCheck 13350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13350_17411 : (List.range' 17411 10).all (neighborCheck 13350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13350_17421 : (List.range' 17421 10).all (neighborCheck 13350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13350_17431 : (List.range' 17431 10).all (neighborCheck 13350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13350_17441 : (List.range' 17441 10).all (neighborCheck 13350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13350_17451 : (List.range' 17451 9).all (neighborCheck 13350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13350 : (List.range' 13350 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13350 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13350_17365 partners13350_17371)
      (checked_append 17381 10 20
        partners13350_17381
        (checked_append 17391 10 10 partners13350_17391 partners13350_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13350_17411 partners13350_17421)
      (checked_append 17431 10 19
        partners13350_17431
        (checked_append 17441 10 9 partners13350_17441 partners13350_17451)))))

theorem coverRun13350 : (List.range' 13350 1).all checkCoverage=true :=
  cornerCoverage13350
set_option maxRecDepth 20000 in
theorem coverRun13351 : (List.range' 13351 2).all checkCoverage=true := indexed_coverage_range 13351 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13353_17365 : (List.range' 17365 6).all (neighborCheck 13353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13353_17371 : (List.range' 17371 10).all (neighborCheck 13353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13353_17381 : (List.range' 17381 10).all (neighborCheck 13353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13353_17391 : (List.range' 17391 10).all (neighborCheck 13353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13353_17401 : (List.range' 17401 10).all (neighborCheck 13353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13353_17411 : (List.range' 17411 10).all (neighborCheck 13353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13353_17421 : (List.range' 17421 10).all (neighborCheck 13353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13353_17431 : (List.range' 17431 10).all (neighborCheck 13353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13353_17441 : (List.range' 17441 10).all (neighborCheck 13353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13353_17451 : (List.range' 17451 9).all (neighborCheck 13353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13353 : (List.range' 13353 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13353 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13353_17365 partners13353_17371)
      (checked_append 17381 10 20
        partners13353_17381
        (checked_append 17391 10 10 partners13353_17391 partners13353_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13353_17411 partners13353_17421)
      (checked_append 17431 10 19
        partners13353_17431
        (checked_append 17441 10 9 partners13353_17441 partners13353_17451)))))

theorem coverRun13353 : (List.range' 13353 1).all checkCoverage=true :=
  cornerCoverage13353
set_option maxRecDepth 20000 in
theorem coverRun13354 : (List.range' 13354 2).all checkCoverage=true := indexed_coverage_range 13354 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar24_3 (a : Nat) (lo : 13338≤a) (hi : a<13356) : checkCoverage a=true := by
  by_cases s13347 : a<13347
  ·
    by_cases s13342 : a<13342
    ·
      by_cases s13339 : a<13339
      ·
        exact List.all_eq_true.mp coverRun13338 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13341 : a<13341
        ·
          exact List.all_eq_true.mp coverRun13339 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13341 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13344 : a<13344
      ·
        exact List.all_eq_true.mp coverRun13342 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13345 : a<13345
        ·
          exact List.all_eq_true.mp coverRun13344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13345 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13351 : a<13351
    ·
      by_cases s13348 : a<13348
      ·
        exact List.all_eq_true.mp coverRun13347 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13350 : a<13350
        ·
          exact List.all_eq_true.mp coverRun13348 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13353 : a<13353
      ·
        exact List.all_eq_true.mp coverRun13351 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13354 : a<13354
        ·
          exact List.all_eq_true.mp coverRun13353 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13354 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
