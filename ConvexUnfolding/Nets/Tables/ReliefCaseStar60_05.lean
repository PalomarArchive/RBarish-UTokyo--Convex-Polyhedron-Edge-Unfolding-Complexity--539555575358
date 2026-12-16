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
private theorem partners32430_12714 : (List.range' 12714 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12719 : (List.range' 12719 6).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12725 : (List.range' 12725 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12730 : (List.range' 12730 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12735 : (List.range' 12735 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12740 : (List.range' 12740 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12745 : (List.range' 12745 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12750 : (List.range' 12750 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12755 : (List.range' 12755 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12760 : (List.range' 12760 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12765 : (List.range' 12765 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12770 : (List.range' 12770 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12775 : (List.range' 12775 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12780 : (List.range' 12780 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12785 : (List.range' 12785 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12790 : (List.range' 12790 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12795 : (List.range' 12795 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12800 : (List.range' 12800 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12805 : (List.range' 12805 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12810 : (List.range' 12810 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12815 : (List.range' 12815 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12820 : (List.range' 12820 5).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32430_12825 : (List.range' 12825 2).all (neighborCheck 32430)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32430 : (List.range' 32430 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32430 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 11 15
        (checked_append 12714 5 6 partners32430_12714 partners32430_12719)
        (checked_append 12725 5 10
          partners32430_12725
          (checked_append 12730 5 5 partners32430_12730 partners32430_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32430_12740
          (checked_append 12745 5 5 partners32430_12745 partners32430_12750))
        (checked_append 12755 5 10
          partners32430_12755
          (checked_append 12760 5 5 partners32430_12760 partners32430_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32430_12770
          (checked_append 12775 5 5 partners32430_12775 partners32430_12780))
        (checked_append 12785 5 10
          partners32430_12785
          (checked_append 12790 5 5 partners32430_12790 partners32430_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32430_12800
          (checked_append 12805 5 5 partners32430_12805 partners32430_12810))
        (checked_append 12815 5 7
          partners32430_12815
          (checked_append 12820 5 2 partners32430_12820 partners32430_12825))))))

theorem coverRun32430 : (List.range' 32430 1).all checkCoverage=true :=
  cornerCoverage32430
set_option maxRecDepth 20000 in
theorem coverRun32431 : (List.range' 32431 1).all checkCoverage=true := indexed_coverage_range 32431 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32432_10379 : (List.range' 10379 6).all (neighborCheck 32432)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32432_10385 : (List.range' 10385 5).all (neighborCheck 32432)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32432_10390 : (List.range' 10390 5).all (neighborCheck 32432)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32432_10395 : (List.range' 10395 5).all (neighborCheck 32432)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32432 : (List.range' 32432 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32432 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 6 5 partners32432_10379 partners32432_10385)
    (checked_append 10390 5 5 partners32432_10390 partners32432_10395)))

theorem coverRun32432 : (List.range' 32432 1).all checkCoverage=true :=
  cornerCoverage32432
set_option maxRecDepth 20000 in
private theorem partners32433_12714 : (List.range' 12714 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12719 : (List.range' 12719 6).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12725 : (List.range' 12725 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12730 : (List.range' 12730 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12735 : (List.range' 12735 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12740 : (List.range' 12740 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12745 : (List.range' 12745 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12750 : (List.range' 12750 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12755 : (List.range' 12755 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12760 : (List.range' 12760 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12765 : (List.range' 12765 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12770 : (List.range' 12770 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12775 : (List.range' 12775 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12780 : (List.range' 12780 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12785 : (List.range' 12785 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12790 : (List.range' 12790 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12795 : (List.range' 12795 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12800 : (List.range' 12800 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12805 : (List.range' 12805 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12810 : (List.range' 12810 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12815 : (List.range' 12815 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12820 : (List.range' 12820 5).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32433_12825 : (List.range' 12825 2).all (neighborCheck 32433)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32433 : (List.range' 32433 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32433 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 11 15
        (checked_append 12714 5 6 partners32433_12714 partners32433_12719)
        (checked_append 12725 5 10
          partners32433_12725
          (checked_append 12730 5 5 partners32433_12730 partners32433_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32433_12740
          (checked_append 12745 5 5 partners32433_12745 partners32433_12750))
        (checked_append 12755 5 10
          partners32433_12755
          (checked_append 12760 5 5 partners32433_12760 partners32433_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32433_12770
          (checked_append 12775 5 5 partners32433_12775 partners32433_12780))
        (checked_append 12785 5 10
          partners32433_12785
          (checked_append 12790 5 5 partners32433_12790 partners32433_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32433_12800
          (checked_append 12805 5 5 partners32433_12805 partners32433_12810))
        (checked_append 12815 5 7
          partners32433_12815
          (checked_append 12820 5 2 partners32433_12820 partners32433_12825))))))

theorem coverRun32433 : (List.range' 32433 1).all checkCoverage=true :=
  cornerCoverage32433
set_option maxRecDepth 20000 in
theorem coverRun32434 : (List.range' 32434 2).all checkCoverage=true := indexed_coverage_range 32434 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_5 (a : Nat) (lo : 32430≤a) (hi : a<32436) : checkCoverage a=true := by
  by_cases s32432 : a<32432
  ·
    by_cases s32431 : a<32431
    ·
      exact List.all_eq_true.mp coverRun32430 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32431 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32433 : a<32433
    ·
      exact List.all_eq_true.mp coverRun32432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32434 : a<32434
      ·
        exact List.all_eq_true.mp coverRun32433 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32434 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
