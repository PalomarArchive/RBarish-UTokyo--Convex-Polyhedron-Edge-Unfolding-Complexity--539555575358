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
private theorem partners32770_17287 : (List.range' 17287 6).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17293 : (List.range' 17293 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17298 : (List.range' 17298 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17303 : (List.range' 17303 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17308 : (List.range' 17308 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17313 : (List.range' 17313 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17318 : (List.range' 17318 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17323 : (List.range' 17323 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17328 : (List.range' 17328 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17333 : (List.range' 17333 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17338 : (List.range' 17338 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17343 : (List.range' 17343 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17348 : (List.range' 17348 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17353 : (List.range' 17353 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17358 : (List.range' 17358 5).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32770_17363 : (List.range' 17363 2).all (neighborCheck 32770)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32770 : (List.range' 32770 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32770 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 6 5 partners32770_17287 partners32770_17293)
        (checked_append 17298 5 5 partners32770_17298 partners32770_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32770_17308 partners32770_17313)
        (checked_append 17318 5 5 partners32770_17318 partners32770_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32770_17328 partners32770_17333)
        (checked_append 17338 5 5 partners32770_17338 partners32770_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32770_17348 partners32770_17353)
        (checked_append 17358 5 2 partners32770_17358 partners32770_17363)))))

theorem coverRun32770 : (List.range' 32770 1).all checkCoverage=true :=
  cornerCoverage32770
set_option maxRecDepth 20000 in
theorem coverRun32771 : (List.range' 32771 1).all checkCoverage=true := indexed_coverage_range 32771 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32772_17287 : (List.range' 17287 6).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17293 : (List.range' 17293 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17298 : (List.range' 17298 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17303 : (List.range' 17303 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17308 : (List.range' 17308 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17313 : (List.range' 17313 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17318 : (List.range' 17318 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17323 : (List.range' 17323 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17328 : (List.range' 17328 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17333 : (List.range' 17333 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17338 : (List.range' 17338 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17343 : (List.range' 17343 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17348 : (List.range' 17348 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17353 : (List.range' 17353 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17358 : (List.range' 17358 5).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32772_17363 : (List.range' 17363 2).all (neighborCheck 32772)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32772 : (List.range' 32772 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32772 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 6 5 partners32772_17287 partners32772_17293)
        (checked_append 17298 5 5 partners32772_17298 partners32772_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32772_17308 partners32772_17313)
        (checked_append 17318 5 5 partners32772_17318 partners32772_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32772_17328 partners32772_17333)
        (checked_append 17338 5 5 partners32772_17338 partners32772_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32772_17348 partners32772_17353)
        (checked_append 17358 5 2 partners32772_17358 partners32772_17363)))))

theorem coverRun32772 : (List.range' 32772 1).all checkCoverage=true :=
  cornerCoverage32772
set_option maxRecDepth 20000 in
private theorem partners32773_17365 : (List.range' 17365 6).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17371 : (List.range' 17371 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17376 : (List.range' 17376 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17381 : (List.range' 17381 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17386 : (List.range' 17386 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17391 : (List.range' 17391 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17396 : (List.range' 17396 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17401 : (List.range' 17401 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17406 : (List.range' 17406 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17411 : (List.range' 17411 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17416 : (List.range' 17416 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17421 : (List.range' 17421 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17426 : (List.range' 17426 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17431 : (List.range' 17431 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17436 : (List.range' 17436 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17441 : (List.range' 17441 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17446 : (List.range' 17446 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17451 : (List.range' 17451 5).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32773_17456 : (List.range' 17456 4).all (neighborCheck 32773)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32773 : (List.range' 32773 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32773 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 21 25
      (checked_append 17365 11 10
        (checked_append 17365 6 5 partners32773_17365 partners32773_17371)
        (checked_append 17376 5 5 partners32773_17376 partners32773_17381))
      (checked_append 17386 10 15
        (checked_append 17386 5 5 partners32773_17386 partners32773_17391)
        (checked_append 17396 5 10
          partners32773_17396
          (checked_append 17401 5 5 partners32773_17401 partners32773_17406))))
    (checked_append 17411 25 24
      (checked_append 17411 10 15
        (checked_append 17411 5 5 partners32773_17411 partners32773_17416)
        (checked_append 17421 5 10
          partners32773_17421
          (checked_append 17426 5 5 partners32773_17426 partners32773_17431)))
      (checked_append 17436 10 14
        (checked_append 17436 5 5 partners32773_17436 partners32773_17441)
        (checked_append 17446 5 9
          partners32773_17446
          (checked_append 17451 5 4 partners32773_17451 partners32773_17456))))))

theorem coverRun32773 : (List.range' 32773 1).all checkCoverage=true :=
  cornerCoverage32773
set_option maxRecDepth 20000 in
theorem coverRun32774 : (List.range' 32774 1).all checkCoverage=true := indexed_coverage_range 32774 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_17 (a : Nat) (lo : 32770≤a) (hi : a<32775) : checkCoverage a=true := by
  by_cases s32772 : a<32772
  ·
    by_cases s32771 : a<32771
    ·
      exact List.all_eq_true.mp coverRun32770 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32771 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32773 : a<32773
    ·
      exact List.all_eq_true.mp coverRun32772 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32774 : a<32774
      ·
        exact List.all_eq_true.mp coverRun32773 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
