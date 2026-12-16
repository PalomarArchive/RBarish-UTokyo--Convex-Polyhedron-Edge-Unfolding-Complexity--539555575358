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
private theorem partners32412_12714 : (List.range' 12714 6).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12720 : (List.range' 12720 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12725 : (List.range' 12725 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12730 : (List.range' 12730 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12735 : (List.range' 12735 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12740 : (List.range' 12740 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12745 : (List.range' 12745 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12750 : (List.range' 12750 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12755 : (List.range' 12755 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12760 : (List.range' 12760 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12765 : (List.range' 12765 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12770 : (List.range' 12770 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12775 : (List.range' 12775 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12780 : (List.range' 12780 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12785 : (List.range' 12785 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12790 : (List.range' 12790 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12795 : (List.range' 12795 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12800 : (List.range' 12800 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12805 : (List.range' 12805 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12810 : (List.range' 12810 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12815 : (List.range' 12815 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12820 : (List.range' 12820 5).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32412_12825 : (List.range' 12825 2).all (neighborCheck 32412)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32412 : (List.range' 32412 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32412 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 11 15
        (checked_append 12714 6 5 partners32412_12714 partners32412_12720)
        (checked_append 12725 5 10
          partners32412_12725
          (checked_append 12730 5 5 partners32412_12730 partners32412_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32412_12740
          (checked_append 12745 5 5 partners32412_12745 partners32412_12750))
        (checked_append 12755 5 10
          partners32412_12755
          (checked_append 12760 5 5 partners32412_12760 partners32412_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32412_12770
          (checked_append 12775 5 5 partners32412_12775 partners32412_12780))
        (checked_append 12785 5 10
          partners32412_12785
          (checked_append 12790 5 5 partners32412_12790 partners32412_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32412_12800
          (checked_append 12805 5 5 partners32412_12805 partners32412_12810))
        (checked_append 12815 5 7
          partners32412_12815
          (checked_append 12820 5 2 partners32412_12820 partners32412_12825))))))

theorem coverRun32412 : (List.range' 32412 1).all checkCoverage=true :=
  cornerCoverage32412
set_option maxRecDepth 20000 in
private theorem partners32413_10379 : (List.range' 10379 6).all (neighborCheck 32413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32413_10385 : (List.range' 10385 5).all (neighborCheck 32413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32413_10390 : (List.range' 10390 5).all (neighborCheck 32413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32413_10395 : (List.range' 10395 5).all (neighborCheck 32413)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32413 : (List.range' 32413 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32413 10379 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10379 11 10
    (checked_append 10379 6 5 partners32413_10379 partners32413_10385)
    (checked_append 10390 5 5 partners32413_10390 partners32413_10395)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32414 : (List.range' 32414 1).all checkCoverage=true := indexed_coverage_range 32414 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32413 : (List.range' 32413 2).all checkCoverage=true :=
  (checked_append 32413 1 1 cornerCoverage32413 cornerBlock32414)
set_option maxRecDepth 20000 in
private theorem partners32415_12714 : (List.range' 12714 6).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12720 : (List.range' 12720 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12725 : (List.range' 12725 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12730 : (List.range' 12730 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12735 : (List.range' 12735 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12740 : (List.range' 12740 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12745 : (List.range' 12745 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12750 : (List.range' 12750 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12755 : (List.range' 12755 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12760 : (List.range' 12760 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12765 : (List.range' 12765 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12770 : (List.range' 12770 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12775 : (List.range' 12775 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12780 : (List.range' 12780 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12785 : (List.range' 12785 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12790 : (List.range' 12790 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12795 : (List.range' 12795 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12800 : (List.range' 12800 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12805 : (List.range' 12805 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12810 : (List.range' 12810 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12815 : (List.range' 12815 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12820 : (List.range' 12820 5).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32415_12825 : (List.range' 12825 2).all (neighborCheck 32415)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32415 : (List.range' 32415 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32415 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 11 15
        (checked_append 12714 6 5 partners32415_12714 partners32415_12720)
        (checked_append 12725 5 10
          partners32415_12725
          (checked_append 12730 5 5 partners32415_12730 partners32415_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32415_12740
          (checked_append 12745 5 5 partners32415_12745 partners32415_12750))
        (checked_append 12755 5 10
          partners32415_12755
          (checked_append 12760 5 5 partners32415_12760 partners32415_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32415_12770
          (checked_append 12775 5 5 partners32415_12775 partners32415_12780))
        (checked_append 12785 5 10
          partners32415_12785
          (checked_append 12790 5 5 partners32415_12790 partners32415_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32415_12800
          (checked_append 12805 5 5 partners32415_12805 partners32415_12810))
        (checked_append 12815 5 7
          partners32415_12815
          (checked_append 12820 5 2 partners32415_12820 partners32415_12825))))))

theorem coverRun32415 : (List.range' 32415 1).all checkCoverage=true :=
  cornerCoverage32415
set_option maxRecDepth 20000 in
theorem coverRun32416 : (List.range' 32416 2).all checkCoverage=true := indexed_coverage_range 32416 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_2 (a : Nat) (lo : 32412≤a) (hi : a<32418) : checkCoverage a=true := by
  by_cases s32415 : a<32415
  ·
    by_cases s32413 : a<32413
    ·
      exact List.all_eq_true.mp coverRun32412 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32413 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32416 : a<32416
    ·
      exact List.all_eq_true.mp coverRun32415 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
