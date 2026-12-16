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
private theorem partners32826_17287 : (List.range' 17287 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17292 : (List.range' 17292 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17297 : (List.range' 17297 6).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17303 : (List.range' 17303 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17308 : (List.range' 17308 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17313 : (List.range' 17313 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17318 : (List.range' 17318 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17323 : (List.range' 17323 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17328 : (List.range' 17328 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17333 : (List.range' 17333 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17338 : (List.range' 17338 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17343 : (List.range' 17343 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17348 : (List.range' 17348 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17353 : (List.range' 17353 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17358 : (List.range' 17358 5).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32826_17363 : (List.range' 17363 2).all (neighborCheck 32826)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32826 : (List.range' 32826 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32826 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 10 11
        (checked_append 17287 5 5 partners32826_17287 partners32826_17292)
        (checked_append 17297 6 5 partners32826_17297 partners32826_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32826_17308 partners32826_17313)
        (checked_append 17318 5 5 partners32826_17318 partners32826_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32826_17328 partners32826_17333)
        (checked_append 17338 5 5 partners32826_17338 partners32826_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32826_17348 partners32826_17353)
        (checked_append 17358 5 2 partners32826_17358 partners32826_17363)))))

theorem coverRun32826 : (List.range' 32826 1).all checkCoverage=true :=
  cornerCoverage32826
set_option maxRecDepth 20000 in
private theorem partners32827_14750 : (List.range' 14750 6).all (neighborCheck 32827)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32827_14756 : (List.range' 14756 5).all (neighborCheck 32827)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32827_14761 : (List.range' 14761 5).all (neighborCheck 32827)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32827_14766 : (List.range' 14766 5).all (neighborCheck 32827)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32827 : (List.range' 32827 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32827 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 6 5 partners32827_14750 partners32827_14756)
    (checked_append 14761 5 5 partners32827_14761 partners32827_14766)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32828 : (List.range' 32828 1).all checkCoverage=true := indexed_coverage_range 32828 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32827 : (List.range' 32827 2).all checkCoverage=true :=
  (checked_append 32827 1 1 cornerCoverage32827 cornerBlock32828)
set_option maxRecDepth 20000 in
private theorem partners32829_17287 : (List.range' 17287 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17292 : (List.range' 17292 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17297 : (List.range' 17297 6).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17303 : (List.range' 17303 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17308 : (List.range' 17308 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17313 : (List.range' 17313 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17318 : (List.range' 17318 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17323 : (List.range' 17323 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17328 : (List.range' 17328 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17333 : (List.range' 17333 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17338 : (List.range' 17338 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17343 : (List.range' 17343 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17348 : (List.range' 17348 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17353 : (List.range' 17353 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17358 : (List.range' 17358 5).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32829_17363 : (List.range' 17363 2).all (neighborCheck 32829)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32829 : (List.range' 32829 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32829 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 10 11
        (checked_append 17287 5 5 partners32829_17287 partners32829_17292)
        (checked_append 17297 6 5 partners32829_17297 partners32829_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32829_17308 partners32829_17313)
        (checked_append 17318 5 5 partners32829_17318 partners32829_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32829_17328 partners32829_17333)
        (checked_append 17338 5 5 partners32829_17338 partners32829_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32829_17348 partners32829_17353)
        (checked_append 17358 5 2 partners32829_17358 partners32829_17363)))))

theorem coverRun32829 : (List.range' 32829 1).all checkCoverage=true :=
  cornerCoverage32829
set_option maxRecDepth 20000 in
theorem coverRun32830 : (List.range' 32830 2).all checkCoverage=true := indexed_coverage_range 32830 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32832_17287 : (List.range' 17287 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17292 : (List.range' 17292 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17297 : (List.range' 17297 6).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17303 : (List.range' 17303 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17308 : (List.range' 17308 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17313 : (List.range' 17313 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17318 : (List.range' 17318 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17323 : (List.range' 17323 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17328 : (List.range' 17328 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17333 : (List.range' 17333 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17338 : (List.range' 17338 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17343 : (List.range' 17343 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17348 : (List.range' 17348 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17353 : (List.range' 17353 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17358 : (List.range' 17358 5).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32832_17363 : (List.range' 17363 2).all (neighborCheck 32832)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32832 : (List.range' 32832 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32832 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 10 11
        (checked_append 17287 5 5 partners32832_17287 partners32832_17292)
        (checked_append 17297 6 5 partners32832_17297 partners32832_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32832_17308 partners32832_17313)
        (checked_append 17318 5 5 partners32832_17318 partners32832_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32832_17328 partners32832_17333)
        (checked_append 17338 5 5 partners32832_17338 partners32832_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32832_17348 partners32832_17353)
        (checked_append 17358 5 2 partners32832_17358 partners32832_17363)))))

theorem coverRun32832 : (List.range' 32832 1).all checkCoverage=true :=
  cornerCoverage32832
set_option maxRecDepth 20000 in
private theorem partners32833_14240 : (List.range' 14240 6).all (neighborCheck 32833)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32833_14246 : (List.range' 14246 5).all (neighborCheck 32833)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32833_14251 : (List.range' 14251 1).all (neighborCheck 32833)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32833 : (List.range' 32833 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32833 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 6 6
    partners32833_14240
    (checked_append 14246 5 1 partners32833_14246 partners32833_14251)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32834 : (List.range' 32834 1).all checkCoverage=true := indexed_coverage_range 32834 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32833 : (List.range' 32833 2).all checkCoverage=true :=
  (checked_append 32833 1 1 cornerCoverage32833 cornerBlock32834)
theorem coverageStar60_23 (a : Nat) (lo : 32826≤a) (hi : a<32835) : checkCoverage a=true := by
  by_cases s32830 : a<32830
  ·
    by_cases s32827 : a<32827
    ·
      exact List.all_eq_true.mp coverRun32826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32829 : a<32829
      ·
        exact List.all_eq_true.mp coverRun32827 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32829 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32832 : a<32832
    ·
      exact List.all_eq_true.mp coverRun32830 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32833 : a<32833
      ·
        exact List.all_eq_true.mp coverRun32832 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32833 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
