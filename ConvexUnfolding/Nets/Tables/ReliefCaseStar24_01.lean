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
theorem coverRun13140 : (List.range' 13140 16).all checkCoverage=true := indexed_coverage_range 13140 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13156 : (List.range' 13156 16).all checkCoverage=true := indexed_coverage_range 13156 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13172 : (List.range' 13172 16).all checkCoverage=true := indexed_coverage_range 13172 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13188 : (List.range' 13188 16).all checkCoverage=true := indexed_coverage_range 13188 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13204 : (List.range' 13204 16).all checkCoverage=true := indexed_coverage_range 13204 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13220 : (List.range' 13220 16).all checkCoverage=true := indexed_coverage_range 13220 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13236 : (List.range' 13236 16).all checkCoverage=true := indexed_coverage_range 13236 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13252 : (List.range' 13252 16).all checkCoverage=true := indexed_coverage_range 13252 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13268 : (List.range' 13268 16).all checkCoverage=true := indexed_coverage_range 13268 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13284 : (List.range' 13284 10).all checkCoverage=true := indexed_coverage_range 13284 10 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13294_17365 : (List.range' 17365 6).all (neighborCheck 13294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13294_17371 : (List.range' 17371 10).all (neighborCheck 13294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13294_17381 : (List.range' 17381 10).all (neighborCheck 13294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13294_17391 : (List.range' 17391 10).all (neighborCheck 13294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13294_17401 : (List.range' 17401 10).all (neighborCheck 13294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13294_17411 : (List.range' 17411 10).all (neighborCheck 13294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13294_17421 : (List.range' 17421 10).all (neighborCheck 13294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13294_17431 : (List.range' 17431 10).all (neighborCheck 13294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13294_17441 : (List.range' 17441 10).all (neighborCheck 13294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13294_17451 : (List.range' 17451 9).all (neighborCheck 13294)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13294 : (List.range' 13294 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13294 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13294_17365 partners13294_17371)
      (checked_append 17381 10 20
        partners13294_17381
        (checked_append 17391 10 10 partners13294_17391 partners13294_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13294_17411 partners13294_17421)
      (checked_append 17431 10 19
        partners13294_17431
        (checked_append 17441 10 9 partners13294_17441 partners13294_17451)))))

theorem coverRun13294 : (List.range' 13294 1).all checkCoverage=true :=
  cornerCoverage13294
set_option maxRecDepth 20000 in
theorem coverRun13295 : (List.range' 13295 3).all checkCoverage=true := indexed_coverage_range 13295 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13298_17287 : (List.range' 17287 5).all (neighborCheck 13298)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13298_17292 : (List.range' 17292 5).all (neighborCheck 13298)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13298_17297 : (List.range' 17297 5).all (neighborCheck 13298)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13298_17302 : (List.range' 17302 9).all (neighborCheck 13298)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13298_17311 : (List.range' 17311 10).all (neighborCheck 13298)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13298_17321 : (List.range' 17321 10).all (neighborCheck 13298)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13298_17331 : (List.range' 17331 10).all (neighborCheck 13298)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13298_17341 : (List.range' 17341 10).all (neighborCheck 13298)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13298_17351 : (List.range' 17351 10).all (neighborCheck 13298)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13298_17361 : (List.range' 17361 4).all (neighborCheck 13298)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13298 : (List.range' 13298 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13298 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13298_17287 partners13298_17292)
      (checked_append 17297 5 19
        partners13298_17297
        (checked_append 17302 9 10 partners13298_17302 partners13298_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13298_17321 partners13298_17331)
      (checked_append 17341 10 14
        partners13298_17341
        (checked_append 17351 10 4 partners13298_17351 partners13298_17361)))))

theorem coverRun13298 : (List.range' 13298 1).all checkCoverage=true :=
  cornerCoverage13298
set_option maxRecDepth 20000 in
theorem coverRun13299 : (List.range' 13299 16).all checkCoverage=true := indexed_coverage_range 13299 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13315 : (List.range' 13315 2).all checkCoverage=true := indexed_coverage_range 13315 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners13317_17365 : (List.range' 17365 6).all (neighborCheck 13317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13317_17371 : (List.range' 17371 10).all (neighborCheck 13317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13317_17381 : (List.range' 17381 10).all (neighborCheck 13317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13317_17391 : (List.range' 17391 10).all (neighborCheck 13317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13317_17401 : (List.range' 17401 10).all (neighborCheck 13317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13317_17411 : (List.range' 17411 10).all (neighborCheck 13317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13317_17421 : (List.range' 17421 10).all (neighborCheck 13317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13317_17431 : (List.range' 17431 10).all (neighborCheck 13317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13317_17441 : (List.range' 17441 10).all (neighborCheck 13317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13317_17451 : (List.range' 17451 9).all (neighborCheck 13317)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13317 : (List.range' 13317 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13317 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners13317_17365 partners13317_17371)
      (checked_append 17381 10 20
        partners13317_17381
        (checked_append 17391 10 10 partners13317_17391 partners13317_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners13317_17411 partners13317_17421)
      (checked_append 17431 10 19
        partners13317_17431
        (checked_append 17441 10 9 partners13317_17441 partners13317_17451)))))

theorem coverRun13317 : (List.range' 13317 1).all checkCoverage=true :=
  cornerCoverage13317
set_option maxRecDepth 20000 in
private theorem partners13318_17287 : (List.range' 17287 5).all (neighborCheck 13318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13318_17292 : (List.range' 17292 5).all (neighborCheck 13318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13318_17297 : (List.range' 17297 5).all (neighborCheck 13318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13318_17302 : (List.range' 17302 9).all (neighborCheck 13318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13318_17311 : (List.range' 17311 10).all (neighborCheck 13318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13318_17321 : (List.range' 17321 10).all (neighborCheck 13318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13318_17331 : (List.range' 17331 10).all (neighborCheck 13318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13318_17341 : (List.range' 17341 10).all (neighborCheck 13318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13318_17351 : (List.range' 17351 10).all (neighborCheck 13318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners13318_17361 : (List.range' 17361 4).all (neighborCheck 13318)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage13318 : (List.range' 13318 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 13318 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 34 44
    (checked_append 17287 10 24
      (checked_append 17287 5 5 partners13318_17287 partners13318_17292)
      (checked_append 17297 5 19
        partners13318_17297
        (checked_append 17302 9 10 partners13318_17302 partners13318_17311)))
    (checked_append 17321 20 24
      (checked_append 17321 10 10 partners13318_17321 partners13318_17331)
      (checked_append 17341 10 14
        partners13318_17341
        (checked_append 17351 10 4 partners13318_17351 partners13318_17361)))))

theorem coverRun13318 : (List.range' 13318 1).all checkCoverage=true :=
  cornerCoverage13318
set_option maxRecDepth 20000 in
theorem coverRun13319 : (List.range' 13319 1).all checkCoverage=true := indexed_coverage_range 13319 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar24_1 (a : Nat) (lo : 13140≤a) (hi : a<13320) : checkCoverage a=true := by
  by_cases s13284 : a<13284
  ·
    by_cases s13204 : a<13204
    ·
      by_cases s13172 : a<13172
      ·
        by_cases s13156 : a<13156
        ·
          exact List.all_eq_true.mp coverRun13140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13156 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13188 : a<13188
        ·
          exact List.all_eq_true.mp coverRun13172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13188 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13236 : a<13236
      ·
        by_cases s13220 : a<13220
        ·
          exact List.all_eq_true.mp coverRun13204 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13252 : a<13252
        ·
          exact List.all_eq_true.mp coverRun13236 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13268 : a<13268
          ·
            exact List.all_eq_true.mp coverRun13252 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun13268 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13299 : a<13299
    ·
      by_cases s13295 : a<13295
      ·
        by_cases s13294 : a<13294
        ·
          exact List.all_eq_true.mp coverRun13284 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13294 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13298 : a<13298
        ·
          exact List.all_eq_true.mp coverRun13295 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13298 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13317 : a<13317
      ·
        by_cases s13315 : a<13315
        ·
          exact List.all_eq_true.mp coverRun13299 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13315 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13318 : a<13318
        ·
          exact List.all_eq_true.mp coverRun13317 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13319 : a<13319
          ·
            exact List.all_eq_true.mp coverRun13318 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun13319 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
