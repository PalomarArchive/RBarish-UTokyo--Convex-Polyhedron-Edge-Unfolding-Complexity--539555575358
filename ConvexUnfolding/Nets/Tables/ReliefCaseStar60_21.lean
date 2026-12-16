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
private theorem partners32808_17287 : (List.range' 17287 6).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17293 : (List.range' 17293 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17298 : (List.range' 17298 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17303 : (List.range' 17303 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17308 : (List.range' 17308 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17313 : (List.range' 17313 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17318 : (List.range' 17318 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17323 : (List.range' 17323 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17328 : (List.range' 17328 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17333 : (List.range' 17333 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17338 : (List.range' 17338 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17343 : (List.range' 17343 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17348 : (List.range' 17348 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17353 : (List.range' 17353 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17358 : (List.range' 17358 5).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32808_17363 : (List.range' 17363 2).all (neighborCheck 32808)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32808 : (List.range' 32808 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32808 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 6 5 partners32808_17287 partners32808_17293)
        (checked_append 17298 5 5 partners32808_17298 partners32808_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32808_17308 partners32808_17313)
        (checked_append 17318 5 5 partners32808_17318 partners32808_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32808_17328 partners32808_17333)
        (checked_append 17338 5 5 partners32808_17338 partners32808_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32808_17348 partners32808_17353)
        (checked_append 17358 5 2 partners32808_17358 partners32808_17363)))))

theorem coverRun32808 : (List.range' 32808 1).all checkCoverage=true :=
  cornerCoverage32808
set_option maxRecDepth 20000 in
private theorem partners32809_14387 : (List.range' 14387 6).all (neighborCheck 32809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32809_14393 : (List.range' 14393 5).all (neighborCheck 32809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32809_14398 : (List.range' 14398 5).all (neighborCheck 32809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32809_14403 : (List.range' 14403 2).all (neighborCheck 32809)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32809 : (List.range' 32809 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32809 14387 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14387 11 7
    (checked_append 14387 6 5 partners32809_14387 partners32809_14393)
    (checked_append 14398 5 2 partners32809_14398 partners32809_14403)))

theorem coverRun32809 : (List.range' 32809 1).all checkCoverage=true :=
  cornerCoverage32809
set_option maxRecDepth 20000 in
private theorem partners32810_14240 : (List.range' 14240 6).all (neighborCheck 32810)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32810_14246 : (List.range' 14246 5).all (neighborCheck 32810)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32810_14251 : (List.range' 14251 1).all (neighborCheck 32810)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32810 : (List.range' 32810 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32810 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 6 6
    partners32810_14240
    (checked_append 14246 5 1 partners32810_14246 partners32810_14251)))

theorem coverRun32810 : (List.range' 32810 1).all checkCoverage=true :=
  cornerCoverage32810
set_option maxRecDepth 20000 in
private theorem partners32811_17287 : (List.range' 17287 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17292 : (List.range' 17292 6).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17298 : (List.range' 17298 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17303 : (List.range' 17303 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17308 : (List.range' 17308 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17313 : (List.range' 17313 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17318 : (List.range' 17318 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17323 : (List.range' 17323 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17328 : (List.range' 17328 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17333 : (List.range' 17333 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17338 : (List.range' 17338 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17343 : (List.range' 17343 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17348 : (List.range' 17348 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17353 : (List.range' 17353 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17358 : (List.range' 17358 5).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32811_17363 : (List.range' 17363 2).all (neighborCheck 32811)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32811 : (List.range' 32811 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32811 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 5 6 partners32811_17287 partners32811_17292)
        (checked_append 17298 5 5 partners32811_17298 partners32811_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32811_17308 partners32811_17313)
        (checked_append 17318 5 5 partners32811_17318 partners32811_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32811_17328 partners32811_17333)
        (checked_append 17338 5 5 partners32811_17338 partners32811_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32811_17348 partners32811_17353)
        (checked_append 17358 5 2 partners32811_17358 partners32811_17363)))))

theorem coverRun32811 : (List.range' 32811 1).all checkCoverage=true :=
  cornerCoverage32811
set_option maxRecDepth 20000 in
theorem coverRun32812 : (List.range' 32812 2).all checkCoverage=true := indexed_coverage_range 32812 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32814_17287 : (List.range' 17287 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17292 : (List.range' 17292 6).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17298 : (List.range' 17298 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17303 : (List.range' 17303 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17308 : (List.range' 17308 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17313 : (List.range' 17313 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17318 : (List.range' 17318 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17323 : (List.range' 17323 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17328 : (List.range' 17328 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17333 : (List.range' 17333 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17338 : (List.range' 17338 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17343 : (List.range' 17343 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17348 : (List.range' 17348 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17353 : (List.range' 17353 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17358 : (List.range' 17358 5).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32814_17363 : (List.range' 17363 2).all (neighborCheck 32814)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32814 : (List.range' 32814 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32814 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 5 6 partners32814_17287 partners32814_17292)
        (checked_append 17298 5 5 partners32814_17298 partners32814_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32814_17308 partners32814_17313)
        (checked_append 17318 5 5 partners32814_17318 partners32814_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32814_17328 partners32814_17333)
        (checked_append 17338 5 5 partners32814_17338 partners32814_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32814_17348 partners32814_17353)
        (checked_append 17358 5 2 partners32814_17358 partners32814_17363)))))

theorem coverRun32814 : (List.range' 32814 1).all checkCoverage=true :=
  cornerCoverage32814
set_option maxRecDepth 20000 in
theorem coverRun32815 : (List.range' 32815 2).all checkCoverage=true := indexed_coverage_range 32815 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_21 (a : Nat) (lo : 32808≤a) (hi : a<32817) : checkCoverage a=true := by
  by_cases s32811 : a<32811
  ·
    by_cases s32809 : a<32809
    ·
      exact List.all_eq_true.mp coverRun32808 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32810 : a<32810
      ·
        exact List.all_eq_true.mp coverRun32809 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32810 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32814 : a<32814
    ·
      by_cases s32812 : a<32812
      ·
        exact List.all_eq_true.mp coverRun32811 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32815 : a<32815
      ·
        exact List.all_eq_true.mp coverRun32814 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32815 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
