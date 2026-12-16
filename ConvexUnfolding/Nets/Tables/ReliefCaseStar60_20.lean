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
private theorem partners32802_17287 : (List.range' 17287 6).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17293 : (List.range' 17293 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17298 : (List.range' 17298 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17303 : (List.range' 17303 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17308 : (List.range' 17308 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17313 : (List.range' 17313 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17318 : (List.range' 17318 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17323 : (List.range' 17323 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17328 : (List.range' 17328 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17333 : (List.range' 17333 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17338 : (List.range' 17338 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17343 : (List.range' 17343 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17348 : (List.range' 17348 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17353 : (List.range' 17353 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17358 : (List.range' 17358 5).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32802_17363 : (List.range' 17363 2).all (neighborCheck 32802)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32802 : (List.range' 32802 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32802 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 6 5 partners32802_17287 partners32802_17293)
        (checked_append 17298 5 5 partners32802_17298 partners32802_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32802_17308 partners32802_17313)
        (checked_append 17318 5 5 partners32802_17318 partners32802_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32802_17328 partners32802_17333)
        (checked_append 17338 5 5 partners32802_17338 partners32802_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32802_17348 partners32802_17353)
        (checked_append 17358 5 2 partners32802_17358 partners32802_17363)))))

theorem coverRun32802 : (List.range' 32802 1).all checkCoverage=true :=
  cornerCoverage32802
set_option maxRecDepth 20000 in
theorem coverRun32803 : (List.range' 32803 1).all checkCoverage=true := indexed_coverage_range 32803 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32804_12714 : (List.range' 12714 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12719 : (List.range' 12719 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12724 : (List.range' 12724 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12729 : (List.range' 12729 6).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12735 : (List.range' 12735 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12740 : (List.range' 12740 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12745 : (List.range' 12745 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12750 : (List.range' 12750 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12755 : (List.range' 12755 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12760 : (List.range' 12760 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12765 : (List.range' 12765 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12770 : (List.range' 12770 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12775 : (List.range' 12775 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12780 : (List.range' 12780 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12785 : (List.range' 12785 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12790 : (List.range' 12790 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12795 : (List.range' 12795 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12800 : (List.range' 12800 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12805 : (List.range' 12805 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12810 : (List.range' 12810 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12815 : (List.range' 12815 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12820 : (List.range' 12820 5).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32804_12825 : (List.range' 12825 2).all (neighborCheck 32804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32804 : (List.range' 32804 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32804 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32804_12714 partners32804_12719)
        (checked_append 12724 5 11
          partners32804_12724
          (checked_append 12729 6 5 partners32804_12729 partners32804_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32804_12740
          (checked_append 12745 5 5 partners32804_12745 partners32804_12750))
        (checked_append 12755 5 10
          partners32804_12755
          (checked_append 12760 5 5 partners32804_12760 partners32804_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32804_12770
          (checked_append 12775 5 5 partners32804_12775 partners32804_12780))
        (checked_append 12785 5 10
          partners32804_12785
          (checked_append 12790 5 5 partners32804_12790 partners32804_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32804_12800
          (checked_append 12805 5 5 partners32804_12805 partners32804_12810))
        (checked_append 12815 5 7
          partners32804_12815
          (checked_append 12820 5 2 partners32804_12820 partners32804_12825))))))

theorem coverRun32804 : (List.range' 32804 1).all checkCoverage=true :=
  cornerCoverage32804
set_option maxRecDepth 20000 in
private theorem partners32805_17287 : (List.range' 17287 6).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17293 : (List.range' 17293 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17298 : (List.range' 17298 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17303 : (List.range' 17303 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17308 : (List.range' 17308 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17313 : (List.range' 17313 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17318 : (List.range' 17318 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17323 : (List.range' 17323 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17328 : (List.range' 17328 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17333 : (List.range' 17333 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17338 : (List.range' 17338 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17343 : (List.range' 17343 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17348 : (List.range' 17348 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17353 : (List.range' 17353 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17358 : (List.range' 17358 5).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32805_17363 : (List.range' 17363 2).all (neighborCheck 32805)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32805 : (List.range' 32805 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32805 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 11 10
        (checked_append 17287 6 5 partners32805_17287 partners32805_17293)
        (checked_append 17298 5 5 partners32805_17298 partners32805_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32805_17308 partners32805_17313)
        (checked_append 17318 5 5 partners32805_17318 partners32805_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32805_17328 partners32805_17333)
        (checked_append 17338 5 5 partners32805_17338 partners32805_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32805_17348 partners32805_17353)
        (checked_append 17358 5 2 partners32805_17358 partners32805_17363)))))

theorem coverRun32805 : (List.range' 32805 1).all checkCoverage=true :=
  cornerCoverage32805
set_option maxRecDepth 20000 in
private theorem cornerBlock32806 : (List.range' 32806 1).all checkCoverage=true := indexed_coverage_range 32806 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32807_14052 : (List.range' 14052 6).all (neighborCheck 32807)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32807_14058 : (List.range' 14058 5).all (neighborCheck 32807)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32807_14063 : (List.range' 14063 5).all (neighborCheck 32807)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32807 : (List.range' 32807 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32807 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 6 10
    partners32807_14052
    (checked_append 14058 5 5 partners32807_14058 partners32807_14063)))

theorem coverRun32806 : (List.range' 32806 2).all checkCoverage=true :=
  (checked_append 32806 1 1 cornerBlock32806 cornerCoverage32807)
theorem coverageStar60_20 (a : Nat) (lo : 32802≤a) (hi : a<32808) : checkCoverage a=true := by
  by_cases s32804 : a<32804
  ·
    by_cases s32803 : a<32803
    ·
      exact List.all_eq_true.mp coverRun32802 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32803 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32805 : a<32805
    ·
      exact List.all_eq_true.mp coverRun32804 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32806 : a<32806
      ·
        exact List.all_eq_true.mp coverRun32805 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32806 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
