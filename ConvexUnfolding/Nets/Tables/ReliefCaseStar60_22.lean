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
private theorem partners32817_17287 : (List.range' 17287 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17292 : (List.range' 17292 6).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17298 : (List.range' 17298 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17303 : (List.range' 17303 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17308 : (List.range' 17308 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17313 : (List.range' 17313 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17318 : (List.range' 17318 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17323 : (List.range' 17323 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17328 : (List.range' 17328 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17333 : (List.range' 17333 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17338 : (List.range' 17338 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17343 : (List.range' 17343 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17348 : (List.range' 17348 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17353 : (List.range' 17353 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17358 : (List.range' 17358 5).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32817_17363 : (List.range' 17363 2).all (neighborCheck 32817)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32817 : (List.range' 32817 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32817 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 5 6 partners32817_17287 partners32817_17292)
        (checked_append 17298 5 5 partners32817_17298 partners32817_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32817_17308 partners32817_17313)
        (checked_append 17318 5 5 partners32817_17318 partners32817_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32817_17328 partners32817_17333)
        (checked_append 17338 5 5 partners32817_17338 partners32817_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32817_17348 partners32817_17353)
        (checked_append 17358 5 2 partners32817_17358 partners32817_17363)))))

theorem coverRun32817 : (List.range' 32817 1).all checkCoverage=true :=
  cornerCoverage32817
set_option maxRecDepth 20000 in
private theorem cornerBlock32818 : (List.range' 32818 1).all checkCoverage=true := indexed_coverage_range 32818 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32819_14387 : (List.range' 14387 6).all (neighborCheck 32819)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32819_14393 : (List.range' 14393 5).all (neighborCheck 32819)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32819_14398 : (List.range' 14398 5).all (neighborCheck 32819)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32819_14403 : (List.range' 14403 2).all (neighborCheck 32819)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32819 : (List.range' 32819 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32819 14387 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14387 11 7
    (checked_append 14387 6 5 partners32819_14387 partners32819_14393)
    (checked_append 14398 5 2 partners32819_14398 partners32819_14403)))

theorem coverRun32818 : (List.range' 32818 2).all checkCoverage=true :=
  (checked_append 32818 1 1 cornerBlock32818 cornerCoverage32819)
set_option maxRecDepth 20000 in
private theorem partners32820_17287 : (List.range' 17287 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17292 : (List.range' 17292 6).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17298 : (List.range' 17298 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17303 : (List.range' 17303 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17308 : (List.range' 17308 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17313 : (List.range' 17313 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17318 : (List.range' 17318 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17323 : (List.range' 17323 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17328 : (List.range' 17328 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17333 : (List.range' 17333 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17338 : (List.range' 17338 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17343 : (List.range' 17343 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17348 : (List.range' 17348 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17353 : (List.range' 17353 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17358 : (List.range' 17358 5).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32820_17363 : (List.range' 17363 2).all (neighborCheck 32820)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32820 : (List.range' 32820 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32820 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 5 6 partners32820_17287 partners32820_17292)
        (checked_append 17298 5 5 partners32820_17298 partners32820_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32820_17308 partners32820_17313)
        (checked_append 17318 5 5 partners32820_17318 partners32820_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32820_17328 partners32820_17333)
        (checked_append 17338 5 5 partners32820_17338 partners32820_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32820_17348 partners32820_17353)
        (checked_append 17358 5 2 partners32820_17358 partners32820_17363)))))

theorem coverRun32820 : (List.range' 32820 1).all checkCoverage=true :=
  cornerCoverage32820
set_option maxRecDepth 20000 in
theorem coverRun32821 : (List.range' 32821 2).all checkCoverage=true := indexed_coverage_range 32821 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32823_17287 : (List.range' 17287 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17292 : (List.range' 17292 6).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17298 : (List.range' 17298 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17303 : (List.range' 17303 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17308 : (List.range' 17308 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17313 : (List.range' 17313 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17318 : (List.range' 17318 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17323 : (List.range' 17323 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17328 : (List.range' 17328 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17333 : (List.range' 17333 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17338 : (List.range' 17338 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17343 : (List.range' 17343 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17348 : (List.range' 17348 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17353 : (List.range' 17353 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17358 : (List.range' 17358 5).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32823_17363 : (List.range' 17363 2).all (neighborCheck 32823)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32823 : (List.range' 32823 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32823 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 5 6 partners32823_17287 partners32823_17292)
        (checked_append 17298 5 5 partners32823_17298 partners32823_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32823_17308 partners32823_17313)
        (checked_append 17318 5 5 partners32823_17318 partners32823_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32823_17328 partners32823_17333)
        (checked_append 17338 5 5 partners32823_17338 partners32823_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32823_17348 partners32823_17353)
        (checked_append 17358 5 2 partners32823_17358 partners32823_17363)))))

theorem coverRun32823 : (List.range' 32823 1).all checkCoverage=true :=
  cornerCoverage32823
set_option maxRecDepth 20000 in
private theorem partners32824_14052 : (List.range' 14052 6).all (neighborCheck 32824)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32824_14058 : (List.range' 14058 5).all (neighborCheck 32824)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32824_14063 : (List.range' 14063 5).all (neighborCheck 32824)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32824 : (List.range' 32824 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32824 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 6 10
    partners32824_14052
    (checked_append 14058 5 5 partners32824_14058 partners32824_14063)))

theorem coverRun32824 : (List.range' 32824 1).all checkCoverage=true :=
  cornerCoverage32824
set_option maxRecDepth 20000 in
private theorem partners32825_14750 : (List.range' 14750 6).all (neighborCheck 32825)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32825_14756 : (List.range' 14756 5).all (neighborCheck 32825)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32825_14761 : (List.range' 14761 5).all (neighborCheck 32825)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32825_14766 : (List.range' 14766 5).all (neighborCheck 32825)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32825 : (List.range' 32825 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32825 14750 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14750 11 10
    (checked_append 14750 6 5 partners32825_14750 partners32825_14756)
    (checked_append 14761 5 5 partners32825_14761 partners32825_14766)))

theorem coverRun32825 : (List.range' 32825 1).all checkCoverage=true :=
  cornerCoverage32825
theorem coverageStar60_22 (a : Nat) (lo : 32817≤a) (hi : a<32826) : checkCoverage a=true := by
  by_cases s32821 : a<32821
  ·
    by_cases s32818 : a<32818
    ·
      exact List.all_eq_true.mp coverRun32817 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32820 : a<32820
      ·
        exact List.all_eq_true.mp coverRun32818 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32824 : a<32824
    ·
      by_cases s32823 : a<32823
      ·
        exact List.all_eq_true.mp coverRun32821 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32823 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32825 : a<32825
      ·
        exact List.all_eq_true.mp coverRun32824 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32825 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
