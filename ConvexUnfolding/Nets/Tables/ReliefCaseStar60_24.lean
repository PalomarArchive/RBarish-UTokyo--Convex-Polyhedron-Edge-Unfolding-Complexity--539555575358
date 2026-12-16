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
private theorem partners32835_17287 : (List.range' 17287 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17292 : (List.range' 17292 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17297 : (List.range' 17297 6).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17303 : (List.range' 17303 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17308 : (List.range' 17308 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17313 : (List.range' 17313 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17318 : (List.range' 17318 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17323 : (List.range' 17323 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17328 : (List.range' 17328 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17333 : (List.range' 17333 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17338 : (List.range' 17338 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17343 : (List.range' 17343 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17348 : (List.range' 17348 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17353 : (List.range' 17353 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17358 : (List.range' 17358 5).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32835_17363 : (List.range' 17363 2).all (neighborCheck 32835)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32835 : (List.range' 32835 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32835 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 10 11
        (checked_append 17287 5 5 partners32835_17287 partners32835_17292)
        (checked_append 17297 6 5 partners32835_17297 partners32835_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32835_17308 partners32835_17313)
        (checked_append 17318 5 5 partners32835_17318 partners32835_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32835_17328 partners32835_17333)
        (checked_append 17338 5 5 partners32835_17338 partners32835_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32835_17348 partners32835_17353)
        (checked_append 17358 5 2 partners32835_17358 partners32835_17363)))))

theorem coverRun32835 : (List.range' 32835 1).all checkCoverage=true :=
  cornerCoverage32835
set_option maxRecDepth 20000 in
theorem coverRun32836 : (List.range' 32836 2).all checkCoverage=true := indexed_coverage_range 32836 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32838_17287 : (List.range' 17287 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17292 : (List.range' 17292 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17297 : (List.range' 17297 6).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17303 : (List.range' 17303 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17308 : (List.range' 17308 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17313 : (List.range' 17313 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17318 : (List.range' 17318 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17323 : (List.range' 17323 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17328 : (List.range' 17328 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17333 : (List.range' 17333 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17338 : (List.range' 17338 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17343 : (List.range' 17343 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17348 : (List.range' 17348 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17353 : (List.range' 17353 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17358 : (List.range' 17358 5).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32838_17363 : (List.range' 17363 2).all (neighborCheck 32838)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32838 : (List.range' 32838 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32838 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 41 37
    (checked_append 17287 21 20
      (checked_append 17287 10 11
        (checked_append 17287 5 5 partners32838_17287 partners32838_17292)
        (checked_append 17297 6 5 partners32838_17297 partners32838_17303))
      (checked_append 17308 10 10
        (checked_append 17308 5 5 partners32838_17308 partners32838_17313)
        (checked_append 17318 5 5 partners32838_17318 partners32838_17323)))
    (checked_append 17328 20 17
      (checked_append 17328 10 10
        (checked_append 17328 5 5 partners32838_17328 partners32838_17333)
        (checked_append 17338 5 5 partners32838_17338 partners32838_17343))
      (checked_append 17348 10 7
        (checked_append 17348 5 5 partners32838_17348 partners32838_17353)
        (checked_append 17358 5 2 partners32838_17358 partners32838_17363)))))

theorem coverRun32838 : (List.range' 32838 1).all checkCoverage=true :=
  cornerCoverage32838
set_option maxRecDepth 20000 in
theorem coverRun32839 : (List.range' 32839 2).all checkCoverage=true := indexed_coverage_range 32839 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32841_12714 : (List.range' 12714 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12719 : (List.range' 12719 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12724 : (List.range' 12724 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12729 : (List.range' 12729 6).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12735 : (List.range' 12735 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12740 : (List.range' 12740 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12745 : (List.range' 12745 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12750 : (List.range' 12750 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12755 : (List.range' 12755 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12760 : (List.range' 12760 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12765 : (List.range' 12765 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12770 : (List.range' 12770 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12775 : (List.range' 12775 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12780 : (List.range' 12780 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12785 : (List.range' 12785 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12790 : (List.range' 12790 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12795 : (List.range' 12795 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12800 : (List.range' 12800 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12805 : (List.range' 12805 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12810 : (List.range' 12810 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12815 : (List.range' 12815 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12820 : (List.range' 12820 5).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32841_12825 : (List.range' 12825 2).all (neighborCheck 32841)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32841 : (List.range' 32841 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32841 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32841_12714 partners32841_12719)
        (checked_append 12724 5 11
          partners32841_12724
          (checked_append 12729 6 5 partners32841_12729 partners32841_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32841_12740
          (checked_append 12745 5 5 partners32841_12745 partners32841_12750))
        (checked_append 12755 5 10
          partners32841_12755
          (checked_append 12760 5 5 partners32841_12760 partners32841_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32841_12770
          (checked_append 12775 5 5 partners32841_12775 partners32841_12780))
        (checked_append 12785 5 10
          partners32841_12785
          (checked_append 12790 5 5 partners32841_12790 partners32841_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32841_12800
          (checked_append 12805 5 5 partners32841_12805 partners32841_12810))
        (checked_append 12815 5 7
          partners32841_12815
          (checked_append 12820 5 2 partners32841_12820 partners32841_12825))))))

theorem coverRun32841 : (List.range' 32841 1).all checkCoverage=true :=
  cornerCoverage32841
set_option maxRecDepth 20000 in
private theorem cornerBlock32842 : (List.range' 32842 1).all checkCoverage=true := indexed_coverage_range 32842 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32843_14052 : (List.range' 14052 6).all (neighborCheck 32843)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32843_14058 : (List.range' 14058 5).all (neighborCheck 32843)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32843_14063 : (List.range' 14063 5).all (neighborCheck 32843)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32843 : (List.range' 32843 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32843 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 6 10
    partners32843_14052
    (checked_append 14058 5 5 partners32843_14058 partners32843_14063)))

theorem coverRun32842 : (List.range' 32842 2).all checkCoverage=true :=
  (checked_append 32842 1 1 cornerBlock32842 cornerCoverage32843)
theorem coverageStar60_24 (a : Nat) (lo : 32835≤a) (hi : a<32844) : checkCoverage a=true := by
  by_cases s32839 : a<32839
  ·
    by_cases s32836 : a<32836
    ·
      exact List.all_eq_true.mp coverRun32835 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32838 : a<32838
      ·
        exact List.all_eq_true.mp coverRun32836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32838 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32841 : a<32841
    ·
      exact List.all_eq_true.mp coverRun32839 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32842 : a<32842
      ·
        exact List.all_eq_true.mp coverRun32841 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32842 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
