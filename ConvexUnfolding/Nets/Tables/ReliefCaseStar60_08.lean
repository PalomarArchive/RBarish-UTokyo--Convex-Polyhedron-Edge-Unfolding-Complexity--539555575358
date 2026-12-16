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
private theorem partners32448_12714 : (List.range' 12714 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12719 : (List.range' 12719 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12724 : (List.range' 12724 6).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12730 : (List.range' 12730 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12735 : (List.range' 12735 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12740 : (List.range' 12740 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12745 : (List.range' 12745 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12750 : (List.range' 12750 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12755 : (List.range' 12755 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12760 : (List.range' 12760 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12765 : (List.range' 12765 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12770 : (List.range' 12770 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12775 : (List.range' 12775 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12780 : (List.range' 12780 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12785 : (List.range' 12785 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12790 : (List.range' 12790 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12795 : (List.range' 12795 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12800 : (List.range' 12800 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12805 : (List.range' 12805 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12810 : (List.range' 12810 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12815 : (List.range' 12815 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12820 : (List.range' 12820 5).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32448_12825 : (List.range' 12825 2).all (neighborCheck 32448)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32448 : (List.range' 32448 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32448 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32448_12714 partners32448_12719)
        (checked_append 12724 6 10
          partners32448_12724
          (checked_append 12730 5 5 partners32448_12730 partners32448_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32448_12740
          (checked_append 12745 5 5 partners32448_12745 partners32448_12750))
        (checked_append 12755 5 10
          partners32448_12755
          (checked_append 12760 5 5 partners32448_12760 partners32448_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32448_12770
          (checked_append 12775 5 5 partners32448_12775 partners32448_12780))
        (checked_append 12785 5 10
          partners32448_12785
          (checked_append 12790 5 5 partners32448_12790 partners32448_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32448_12800
          (checked_append 12805 5 5 partners32448_12805 partners32448_12810))
        (checked_append 12815 5 7
          partners32448_12815
          (checked_append 12820 5 2 partners32448_12820 partners32448_12825))))))

theorem coverRun32448 : (List.range' 32448 1).all checkCoverage=true :=
  cornerCoverage32448
set_option maxRecDepth 20000 in
theorem coverRun32449 : (List.range' 32449 2).all checkCoverage=true := indexed_coverage_range 32449 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32451_12714 : (List.range' 12714 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12719 : (List.range' 12719 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12724 : (List.range' 12724 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12729 : (List.range' 12729 6).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12735 : (List.range' 12735 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12740 : (List.range' 12740 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12745 : (List.range' 12745 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12750 : (List.range' 12750 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12755 : (List.range' 12755 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12760 : (List.range' 12760 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12765 : (List.range' 12765 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12770 : (List.range' 12770 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12775 : (List.range' 12775 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12780 : (List.range' 12780 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12785 : (List.range' 12785 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12790 : (List.range' 12790 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12795 : (List.range' 12795 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12800 : (List.range' 12800 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12805 : (List.range' 12805 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12810 : (List.range' 12810 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12815 : (List.range' 12815 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12820 : (List.range' 12820 5).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32451_12825 : (List.range' 12825 2).all (neighborCheck 32451)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32451 : (List.range' 32451 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32451 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32451_12714 partners32451_12719)
        (checked_append 12724 5 11
          partners32451_12724
          (checked_append 12729 6 5 partners32451_12729 partners32451_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32451_12740
          (checked_append 12745 5 5 partners32451_12745 partners32451_12750))
        (checked_append 12755 5 10
          partners32451_12755
          (checked_append 12760 5 5 partners32451_12760 partners32451_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32451_12770
          (checked_append 12775 5 5 partners32451_12775 partners32451_12780))
        (checked_append 12785 5 10
          partners32451_12785
          (checked_append 12790 5 5 partners32451_12790 partners32451_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32451_12800
          (checked_append 12805 5 5 partners32451_12805 partners32451_12810))
        (checked_append 12815 5 7
          partners32451_12815
          (checked_append 12820 5 2 partners32451_12820 partners32451_12825))))))

theorem coverRun32451 : (List.range' 32451 1).all checkCoverage=true :=
  cornerCoverage32451
set_option maxRecDepth 20000 in
private theorem cornerBlock32452 : (List.range' 32452 2).all checkCoverage=true := indexed_coverage_range 32452 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32454_11313 : (List.range' 11313 6).all (neighborCheck 32454)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32454_11319 : (List.range' 11319 5).all (neighborCheck 32454)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32454_11324 : (List.range' 11324 5).all (neighborCheck 32454)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32454 : (List.range' 32454 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32454 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 6 10
    partners32454_11313
    (checked_append 11319 5 5 partners32454_11319 partners32454_11324)))

theorem coverRun32452 : (List.range' 32452 3).all checkCoverage=true :=
  (checked_append 32452 2 1 cornerBlock32452 cornerCoverage32454)
set_option maxRecDepth 20000 in
private theorem partners32455_11065 : (List.range' 11065 6).all (neighborCheck 32455)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32455_11071 : (List.range' 11071 5).all (neighborCheck 32455)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32455_11076 : (List.range' 11076 1).all (neighborCheck 32455)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32455 : (List.range' 32455 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32455 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 6 6
    partners32455_11065
    (checked_append 11071 5 1 partners32455_11071 partners32455_11076)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32456 : (List.range' 32456 1).all checkCoverage=true := indexed_coverage_range 32456 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32455 : (List.range' 32455 2).all checkCoverage=true :=
  (checked_append 32455 1 1 cornerCoverage32455 cornerBlock32456)
set_option maxRecDepth 20000 in
private theorem partners32457_11313 : (List.range' 11313 5).all (neighborCheck 32457)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32457_11318 : (List.range' 11318 6).all (neighborCheck 32457)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32457_11324 : (List.range' 11324 5).all (neighborCheck 32457)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32457 : (List.range' 32457 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32457 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 5 11
    partners32457_11313
    (checked_append 11318 6 5 partners32457_11318 partners32457_11324)))

theorem coverRun32457 : (List.range' 32457 1).all checkCoverage=true :=
  cornerCoverage32457
set_option maxRecDepth 20000 in
private theorem partners32458_10379 : (List.range' 10379 6).all (neighborCheck 32458)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32458_10385 : (List.range' 10385 5).all (neighborCheck 32458)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32458_10390 : (List.range' 10390 5).all (neighborCheck 32458)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32458_10395 : (List.range' 10395 5).all (neighborCheck 32458)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32458 : (List.range' 32458 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32458 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 6 5 partners32458_10379 partners32458_10385)
    (checked_append 10390 5 5 partners32458_10390 partners32458_10395)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32459 : (List.range' 32459 1).all checkCoverage=true := indexed_coverage_range 32459 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32458 : (List.range' 32458 2).all checkCoverage=true :=
  (checked_append 32458 1 1 cornerCoverage32458 cornerBlock32459)
theorem coverageStar60_8 (a : Nat) (lo : 32448≤a) (hi : a<32460) : checkCoverage a=true := by
  by_cases s32452 : a<32452
  ·
    by_cases s32449 : a<32449
    ·
      exact List.all_eq_true.mp coverRun32448 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32451 : a<32451
      ·
        exact List.all_eq_true.mp coverRun32449 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32451 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32457 : a<32457
    ·
      by_cases s32455 : a<32455
      ·
        exact List.all_eq_true.mp coverRun32452 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32455 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32458 : a<32458
      ·
        exact List.all_eq_true.mp coverRun32457 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32458 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
