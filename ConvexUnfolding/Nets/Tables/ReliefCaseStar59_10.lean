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
private theorem partners32371_12714 : (List.range' 12714 6).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12720 : (List.range' 12720 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12725 : (List.range' 12725 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12730 : (List.range' 12730 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12735 : (List.range' 12735 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12740 : (List.range' 12740 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12745 : (List.range' 12745 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12750 : (List.range' 12750 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12755 : (List.range' 12755 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12760 : (List.range' 12760 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12765 : (List.range' 12765 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12770 : (List.range' 12770 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12775 : (List.range' 12775 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12780 : (List.range' 12780 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12785 : (List.range' 12785 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12790 : (List.range' 12790 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12795 : (List.range' 12795 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12800 : (List.range' 12800 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12805 : (List.range' 12805 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12810 : (List.range' 12810 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12815 : (List.range' 12815 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12820 : (List.range' 12820 5).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32371_12825 : (List.range' 12825 2).all (neighborCheck 32371)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32371 : (List.range' 32371 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32371 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 11 15
        (checked_append 12714 6 5 partners32371_12714 partners32371_12720)
        (checked_append 12725 5 10
          partners32371_12725
          (checked_append 12730 5 5 partners32371_12730 partners32371_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32371_12740
          (checked_append 12745 5 5 partners32371_12745 partners32371_12750))
        (checked_append 12755 5 10
          partners32371_12755
          (checked_append 12760 5 5 partners32371_12760 partners32371_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32371_12770
          (checked_append 12775 5 5 partners32371_12775 partners32371_12780))
        (checked_append 12785 5 10
          partners32371_12785
          (checked_append 12790 5 5 partners32371_12790 partners32371_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32371_12800
          (checked_append 12805 5 5 partners32371_12805 partners32371_12810))
        (checked_append 12815 5 7
          partners32371_12815
          (checked_append 12820 5 2 partners32371_12820 partners32371_12825))))))

theorem coverRun32371 : (List.range' 32371 1).all checkCoverage=true :=
  cornerCoverage32371
set_option maxRecDepth 20000 in
theorem coverRun32372 : (List.range' 32372 1).all checkCoverage=true := indexed_coverage_range 32372 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32373_6467 : (List.range' 6467 6).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6473 : (List.range' 6473 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6478 : (List.range' 6478 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6483 : (List.range' 6483 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6488 : (List.range' 6488 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6493 : (List.range' 6493 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6498 : (List.range' 6498 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6503 : (List.range' 6503 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6508 : (List.range' 6508 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6513 : (List.range' 6513 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6518 : (List.range' 6518 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6523 : (List.range' 6523 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6528 : (List.range' 6528 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6533 : (List.range' 6533 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6538 : (List.range' 6538 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6543 : (List.range' 6543 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6548 : (List.range' 6548 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6553 : (List.range' 6553 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6558 : (List.range' 6558 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6563 : (List.range' 6563 5).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32373_6568 : (List.range' 6568 2).all (neighborCheck 32373)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32373 : (List.range' 32373 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32373 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 6 5 partners32373_6467 partners32373_6473)
        (checked_append 6478 5 10
          partners32373_6478
          (checked_append 6483 5 5 partners32373_6483 partners32373_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32373_6493 partners32373_6498)
        (checked_append 6503 5 10
          partners32373_6503
          (checked_append 6508 5 5 partners32373_6508 partners32373_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32373_6518 partners32373_6523)
        (checked_append 6528 5 10
          partners32373_6528
          (checked_append 6533 5 5 partners32373_6533 partners32373_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32373_6543
          (checked_append 6548 5 5 partners32373_6548 partners32373_6553))
        (checked_append 6558 5 7
          partners32373_6558
          (checked_append 6563 5 2 partners32373_6563 partners32373_6568))))))

theorem coverRun32373 : (List.range' 32373 1).all checkCoverage=true :=
  cornerCoverage32373
set_option maxRecDepth 20000 in
private theorem partners32374_11313 : (List.range' 11313 6).all (neighborCheck 32374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32374_11319 : (List.range' 11319 5).all (neighborCheck 32374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32374_11324 : (List.range' 11324 5).all (neighborCheck 32374)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32374 : (List.range' 32374 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32374 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 6 10
    partners32374_11313
    (checked_append 11319 5 5 partners32374_11319 partners32374_11324)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32375 : (List.range' 32375 1).all checkCoverage=true := indexed_coverage_range 32375 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32374 : (List.range' 32374 2).all checkCoverage=true :=
  (checked_append 32374 1 1 cornerCoverage32374 cornerBlock32375)
theorem coverageStar59_10 (a : Nat) (lo : 32371≤a) (hi : a<32376) : checkCoverage a=true := by
  by_cases s32373 : a<32373
  ·
    by_cases s32372 : a<32372
    ·
      exact List.all_eq_true.mp coverRun32371 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32372 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32374 : a<32374
    ·
      exact List.all_eq_true.mp coverRun32373 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
