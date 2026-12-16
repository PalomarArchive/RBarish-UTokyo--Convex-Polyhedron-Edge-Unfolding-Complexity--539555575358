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
theorem coverRun32214 : (List.range' 32214 16).all checkCoverage=true := indexed_coverage_range 32214 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32230 : (List.range' 32230 16).all checkCoverage=true := indexed_coverage_range 32230 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32246 : (List.range' 32246 16).all checkCoverage=true := indexed_coverage_range 32246 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32262 : (List.range' 32262 16).all checkCoverage=true := indexed_coverage_range 32262 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32278 : (List.range' 32278 16).all checkCoverage=true := indexed_coverage_range 32278 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32294 : (List.range' 32294 16).all checkCoverage=true := indexed_coverage_range 32294 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32310 : (List.range' 32310 16).all checkCoverage=true := indexed_coverage_range 32310 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32326 : (List.range' 32326 16).all checkCoverage=true := indexed_coverage_range 32326 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem cornerBlock32342 : (List.range' 32342 4).all checkCoverage=true := indexed_coverage_range 32342 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32346_9535 : (List.range' 9535 6).all (neighborCheck 32346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32346_9541 : (List.range' 9541 5).all (neighborCheck 32346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32346_9546 : (List.range' 9546 1).all (neighborCheck 32346)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32346 : (List.range' 32346 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32346 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 6 6
    partners32346_9535
    (checked_append 9541 5 1 partners32346_9541 partners32346_9546)))

theorem coverRun32342 : (List.range' 32342 5).all checkCoverage=true :=
  (checked_append 32342 4 1 cornerBlock32342 cornerCoverage32346)
set_option maxRecDepth 20000 in
private theorem partners32347_6467 : (List.range' 6467 6).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6473 : (List.range' 6473 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6478 : (List.range' 6478 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6483 : (List.range' 6483 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6488 : (List.range' 6488 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6493 : (List.range' 6493 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6498 : (List.range' 6498 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6503 : (List.range' 6503 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6508 : (List.range' 6508 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6513 : (List.range' 6513 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6518 : (List.range' 6518 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6523 : (List.range' 6523 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6528 : (List.range' 6528 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6533 : (List.range' 6533 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6538 : (List.range' 6538 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6543 : (List.range' 6543 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6548 : (List.range' 6548 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6553 : (List.range' 6553 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6558 : (List.range' 6558 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6563 : (List.range' 6563 5).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32347_6568 : (List.range' 6568 2).all (neighborCheck 32347)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32347 : (List.range' 32347 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32347 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 6 5 partners32347_6467 partners32347_6473)
        (checked_append 6478 5 10
          partners32347_6478
          (checked_append 6483 5 5 partners32347_6483 partners32347_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32347_6493 partners32347_6498)
        (checked_append 6503 5 10
          partners32347_6503
          (checked_append 6508 5 5 partners32347_6508 partners32347_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32347_6518 partners32347_6523)
        (checked_append 6528 5 10
          partners32347_6528
          (checked_append 6533 5 5 partners32347_6533 partners32347_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32347_6543
          (checked_append 6548 5 5 partners32347_6548 partners32347_6553))
        (checked_append 6558 5 7
          partners32347_6558
          (checked_append 6563 5 2 partners32347_6563 partners32347_6568))))))

theorem coverRun32347 : (List.range' 32347 1).all checkCoverage=true :=
  cornerCoverage32347
set_option maxRecDepth 20000 in
private theorem cornerBlock32348 : (List.range' 32348 1).all checkCoverage=true := indexed_coverage_range 32348 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32349_9535 : (List.range' 9535 6).all (neighborCheck 32349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32349_9541 : (List.range' 9541 5).all (neighborCheck 32349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32349_9546 : (List.range' 9546 1).all (neighborCheck 32349)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32349 : (List.range' 32349 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32349 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 6 6
    partners32349_9535
    (checked_append 9541 5 1 partners32349_9541 partners32349_9546)))

theorem coverRun32348 : (List.range' 32348 2).all checkCoverage=true :=
  (checked_append 32348 1 1 cornerBlock32348 cornerCoverage32349)
set_option maxRecDepth 20000 in
private theorem partners32350_11313 : (List.range' 11313 6).all (neighborCheck 32350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32350_11319 : (List.range' 11319 5).all (neighborCheck 32350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32350_11324 : (List.range' 11324 5).all (neighborCheck 32350)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32350 : (List.range' 32350 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32350 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 6 10
    partners32350_11313
    (checked_append 11319 5 5 partners32350_11319 partners32350_11324)))

theorem coverRun32350 : (List.range' 32350 1).all checkCoverage=true :=
  cornerCoverage32350
set_option maxRecDepth 20000 in
private theorem partners32351_12714 : (List.range' 12714 6).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12720 : (List.range' 12720 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12725 : (List.range' 12725 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12730 : (List.range' 12730 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12735 : (List.range' 12735 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12740 : (List.range' 12740 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12745 : (List.range' 12745 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12750 : (List.range' 12750 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12755 : (List.range' 12755 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12760 : (List.range' 12760 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12765 : (List.range' 12765 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12770 : (List.range' 12770 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12775 : (List.range' 12775 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12780 : (List.range' 12780 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12785 : (List.range' 12785 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12790 : (List.range' 12790 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12795 : (List.range' 12795 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12800 : (List.range' 12800 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12805 : (List.range' 12805 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12810 : (List.range' 12810 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12815 : (List.range' 12815 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12820 : (List.range' 12820 5).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32351_12825 : (List.range' 12825 2).all (neighborCheck 32351)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32351 : (List.range' 32351 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32351 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 11 15
        (checked_append 12714 6 5 partners32351_12714 partners32351_12720)
        (checked_append 12725 5 10
          partners32351_12725
          (checked_append 12730 5 5 partners32351_12730 partners32351_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32351_12740
          (checked_append 12745 5 5 partners32351_12745 partners32351_12750))
        (checked_append 12755 5 10
          partners32351_12755
          (checked_append 12760 5 5 partners32351_12760 partners32351_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32351_12770
          (checked_append 12775 5 5 partners32351_12775 partners32351_12780))
        (checked_append 12785 5 10
          partners32351_12785
          (checked_append 12790 5 5 partners32351_12790 partners32351_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32351_12800
          (checked_append 12805 5 5 partners32351_12805 partners32351_12810))
        (checked_append 12815 5 7
          partners32351_12815
          (checked_append 12820 5 2 partners32351_12820 partners32351_12825))))))

theorem coverRun32351 : (List.range' 32351 1).all checkCoverage=true :=
  cornerCoverage32351
set_option maxRecDepth 20000 in
private theorem partners32352_9535 : (List.range' 9535 6).all (neighborCheck 32352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32352_9541 : (List.range' 9541 5).all (neighborCheck 32352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32352_9546 : (List.range' 9546 1).all (neighborCheck 32352)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32352 : (List.range' 32352 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32352 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 6 6
    partners32352_9535
    (checked_append 9541 5 1 partners32352_9541 partners32352_9546)))

set_option maxRecDepth 20000 in
private theorem partners32353_11065 : (List.range' 11065 6).all (neighborCheck 32353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32353_11071 : (List.range' 11071 5).all (neighborCheck 32353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32353_11076 : (List.range' 11076 1).all (neighborCheck 32353)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32353 : (List.range' 32353 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32353 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 6 6
    partners32353_11065
    (checked_append 11071 5 1 partners32353_11071 partners32353_11076)))

theorem coverRun32352 : (List.range' 32352 2).all checkCoverage=true :=
  (checked_append 32352 1 1 cornerCoverage32352 cornerCoverage32353)
set_option maxRecDepth 20000 in
private theorem partners32354_11313 : (List.range' 11313 6).all (neighborCheck 32354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32354_11319 : (List.range' 11319 5).all (neighborCheck 32354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32354_11324 : (List.range' 11324 5).all (neighborCheck 32354)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32354 : (List.range' 32354 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32354 11313 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11313 6 10
    partners32354_11313
    (checked_append 11319 5 5 partners32354_11319 partners32354_11324)))

set_option maxRecDepth 20000 in
private theorem partners32355_9535 : (List.range' 9535 6).all (neighborCheck 32355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32355_9541 : (List.range' 9541 5).all (neighborCheck 32355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32355_9546 : (List.range' 9546 1).all (neighborCheck 32355)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32355 : (List.range' 32355 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32355 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 6 6
    partners32355_9535
    (checked_append 9541 5 1 partners32355_9541 partners32355_9546)))

theorem coverRun32354 : (List.range' 32354 2).all checkCoverage=true :=
  (checked_append 32354 1 1 cornerCoverage32354 cornerCoverage32355)
theorem coverageStar59_8 (a : Nat) (lo : 32214≤a) (hi : a<32356) : checkCoverage a=true := by
  by_cases s32326 : a<32326
  ·
    by_cases s32262 : a<32262
    ·
      by_cases s32230 : a<32230
      ·
        exact List.all_eq_true.mp coverRun32214 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32246 : a<32246
        ·
          exact List.all_eq_true.mp coverRun32230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32246 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32294 : a<32294
      ·
        by_cases s32278 : a<32278
        ·
          exact List.all_eq_true.mp coverRun32262 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32310 : a<32310
        ·
          exact List.all_eq_true.mp coverRun32294 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32310 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32350 : a<32350
    ·
      by_cases s32347 : a<32347
      ·
        by_cases s32342 : a<32342
        ·
          exact List.all_eq_true.mp coverRun32326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32342 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32348 : a<32348
        ·
          exact List.all_eq_true.mp coverRun32347 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32348 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32352 : a<32352
      ·
        by_cases s32351 : a<32351
        ·
          exact List.all_eq_true.mp coverRun32350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32351 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32354 : a<32354
        ·
          exact List.all_eq_true.mp coverRun32352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32354 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
