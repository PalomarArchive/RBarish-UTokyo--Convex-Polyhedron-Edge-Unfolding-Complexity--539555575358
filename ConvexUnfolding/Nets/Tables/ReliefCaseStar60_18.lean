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
private theorem partners32775_17365 : (List.range' 17365 6).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17371 : (List.range' 17371 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17376 : (List.range' 17376 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17381 : (List.range' 17381 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17386 : (List.range' 17386 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17391 : (List.range' 17391 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17396 : (List.range' 17396 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17401 : (List.range' 17401 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17406 : (List.range' 17406 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17411 : (List.range' 17411 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17416 : (List.range' 17416 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17421 : (List.range' 17421 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17426 : (List.range' 17426 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17431 : (List.range' 17431 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17436 : (List.range' 17436 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17441 : (List.range' 17441 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17446 : (List.range' 17446 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17451 : (List.range' 17451 5).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32775_17456 : (List.range' 17456 4).all (neighborCheck 32775)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32775 : (List.range' 32775 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32775 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 21 25
      (checked_append 17365 11 10
        (checked_append 17365 6 5 partners32775_17365 partners32775_17371)
        (checked_append 17376 5 5 partners32775_17376 partners32775_17381))
      (checked_append 17386 10 15
        (checked_append 17386 5 5 partners32775_17386 partners32775_17391)
        (checked_append 17396 5 10
          partners32775_17396
          (checked_append 17401 5 5 partners32775_17401 partners32775_17406))))
    (checked_append 17411 25 24
      (checked_append 17411 10 15
        (checked_append 17411 5 5 partners32775_17411 partners32775_17416)
        (checked_append 17421 5 10
          partners32775_17421
          (checked_append 17426 5 5 partners32775_17426 partners32775_17431)))
      (checked_append 17436 10 14
        (checked_append 17436 5 5 partners32775_17436 partners32775_17441)
        (checked_append 17446 5 9
          partners32775_17446
          (checked_append 17451 5 4 partners32775_17451 partners32775_17456))))))

theorem coverRun32775 : (List.range' 32775 1).all checkCoverage=true :=
  cornerCoverage32775
set_option maxRecDepth 20000 in
private theorem partners32776_14831 : (List.range' 14831 6).all (neighborCheck 32776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32776_14837 : (List.range' 14837 5).all (neighborCheck 32776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32776_14842 : (List.range' 14842 1).all (neighborCheck 32776)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32776 : (List.range' 32776 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32776 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 6 6
    partners32776_14831
    (checked_append 14837 5 1 partners32776_14837 partners32776_14842)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32777 : (List.range' 32777 1).all checkCoverage=true := indexed_coverage_range 32777 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32778_14831 : (List.range' 14831 6).all (neighborCheck 32778)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32778_14837 : (List.range' 14837 5).all (neighborCheck 32778)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32778_14842 : (List.range' 14842 1).all (neighborCheck 32778)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32778 : (List.range' 32778 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32778 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 6 6
    partners32778_14831
    (checked_append 14837 5 1 partners32778_14837 partners32778_14842)))

theorem coverRun32776 : (List.range' 32776 3).all checkCoverage=true :=
  (checked_append 32776 1 2
    cornerCoverage32776
    (checked_append 32777 1 1 cornerBlock32777 cornerCoverage32778))
set_option maxRecDepth 20000 in
theorem coverRun32779 : (List.range' 32779 1).all checkCoverage=true := indexed_coverage_range 32779 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32780_17287 : (List.range' 17287 6).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17293 : (List.range' 17293 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17298 : (List.range' 17298 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17303 : (List.range' 17303 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17308 : (List.range' 17308 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17313 : (List.range' 17313 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17318 : (List.range' 17318 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17323 : (List.range' 17323 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17328 : (List.range' 17328 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17333 : (List.range' 17333 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17338 : (List.range' 17338 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17343 : (List.range' 17343 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17348 : (List.range' 17348 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17353 : (List.range' 17353 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17358 : (List.range' 17358 5).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32780_17363 : (List.range' 17363 2).all (neighborCheck 32780)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32780 : (List.range' 32780 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32780 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 6 5 partners32780_17287 partners32780_17293)
        (checked_append 17298 5 5 partners32780_17298 partners32780_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32780_17308 partners32780_17313)
        (checked_append 17318 5 5 partners32780_17318 partners32780_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32780_17328 partners32780_17333)
        (checked_append 17338 5 5 partners32780_17338 partners32780_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32780_17348 partners32780_17353)
        (checked_append 17358 5 2 partners32780_17358 partners32780_17363)))))

theorem coverRun32780 : (List.range' 32780 1).all checkCoverage=true :=
  cornerCoverage32780
set_option maxRecDepth 20000 in
private theorem partners32781_14831 : (List.range' 14831 6).all (neighborCheck 32781)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32781_14837 : (List.range' 14837 5).all (neighborCheck 32781)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32781_14842 : (List.range' 14842 1).all (neighborCheck 32781)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32781 : (List.range' 32781 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32781 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 6 6
    partners32781_14831
    (checked_append 14837 5 1 partners32781_14837 partners32781_14842)))

theorem coverRun32781 : (List.range' 32781 1).all checkCoverage=true :=
  cornerCoverage32781
theorem coverageStar60_18 (a : Nat) (lo : 32775≤a) (hi : a<32782) : checkCoverage a=true := by
  by_cases s32779 : a<32779
  ·
    by_cases s32776 : a<32776
    ·
      exact List.all_eq_true.mp coverRun32775 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32776 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32780 : a<32780
    ·
      exact List.all_eq_true.mp coverRun32779 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32781 : a<32781
      ·
        exact List.all_eq_true.mp coverRun32780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32781 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
