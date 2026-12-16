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
private theorem partners32356_10865 : (List.range' 10865 6).all (neighborCheck 32356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32356_10871 : (List.range' 10871 5).all (neighborCheck 32356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32356_10876 : (List.range' 10876 5).all (neighborCheck 32356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32356_10881 : (List.range' 10881 2).all (neighborCheck 32356)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32356 : (List.range' 32356 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32356 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 6 5 partners32356_10865 partners32356_10871)
    (checked_append 10876 5 2 partners32356_10876 partners32356_10881)))

theorem coverRun32356 : (List.range' 32356 1).all checkCoverage=true :=
  cornerCoverage32356
set_option maxRecDepth 20000 in
private theorem partners32357_11065 : (List.range' 11065 6).all (neighborCheck 32357)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32357_11071 : (List.range' 11071 5).all (neighborCheck 32357)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32357_11076 : (List.range' 11076 1).all (neighborCheck 32357)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32357 : (List.range' 32357 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32357 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 6 6
    partners32357_11065
    (checked_append 11071 5 1 partners32357_11071 partners32357_11076)))

set_option maxRecDepth 20000 in
private theorem partners32358_9535 : (List.range' 9535 6).all (neighborCheck 32358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32358_9541 : (List.range' 9541 5).all (neighborCheck 32358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32358_9546 : (List.range' 9546 1).all (neighborCheck 32358)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32358 : (List.range' 32358 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32358 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 6 6
    partners32358_9535
    (checked_append 9541 5 1 partners32358_9541 partners32358_9546)))

theorem coverRun32357 : (List.range' 32357 2).all checkCoverage=true :=
  (checked_append 32357 1 1 cornerCoverage32357 cornerCoverage32358)
set_option maxRecDepth 20000 in
private theorem cornerBlock32359 : (List.range' 32359 2).all checkCoverage=true := indexed_coverage_range 32359 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32361_9535 : (List.range' 9535 6).all (neighborCheck 32361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32361_9541 : (List.range' 9541 5).all (neighborCheck 32361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32361_9546 : (List.range' 9546 1).all (neighborCheck 32361)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32361 : (List.range' 32361 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32361 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 6 6
    partners32361_9535
    (checked_append 9541 5 1 partners32361_9541 partners32361_9546)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32362 : (List.range' 32362 1).all checkCoverage=true := indexed_coverage_range 32362 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32359 : (List.range' 32359 4).all checkCoverage=true :=
  (checked_append 32359 2 2
    cornerBlock32359
    (checked_append 32361 1 1 cornerCoverage32361 cornerBlock32362))
set_option maxRecDepth 20000 in
private theorem cornerBlock32363 : (List.range' 32363 1).all checkCoverage=true := indexed_coverage_range 32363 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32364_9535 : (List.range' 9535 5).all (neighborCheck 32364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32364_9540 : (List.range' 9540 6).all (neighborCheck 32364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32364_9546 : (List.range' 9546 1).all (neighborCheck 32364)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32364 : (List.range' 32364 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32364 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 5 7
    partners32364_9535
    (checked_append 9540 6 1 partners32364_9540 partners32364_9546)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32365 : (List.range' 32365 2).all checkCoverage=true := indexed_coverage_range 32365 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32363 : (List.range' 32363 4).all checkCoverage=true :=
  (checked_append 32363 1 3
    cornerBlock32363
    (checked_append 32364 1 2 cornerCoverage32364 cornerBlock32365))
set_option maxRecDepth 20000 in
private theorem partners32367_9535 : (List.range' 9535 5).all (neighborCheck 32367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32367_9540 : (List.range' 9540 6).all (neighborCheck 32367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32367_9546 : (List.range' 9546 1).all (neighborCheck 32367)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32367 : (List.range' 32367 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32367 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 5 7
    partners32367_9535
    (checked_append 9540 6 1 partners32367_9540 partners32367_9546)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32368 : (List.range' 32368 1).all checkCoverage=true := indexed_coverage_range 32368 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32367 : (List.range' 32367 2).all checkCoverage=true :=
  (checked_append 32367 1 1 cornerCoverage32367 cornerBlock32368)
set_option maxRecDepth 20000 in
private theorem partners32369_10865 : (List.range' 10865 6).all (neighborCheck 32369)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32369_10871 : (List.range' 10871 5).all (neighborCheck 32369)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32369_10876 : (List.range' 10876 5).all (neighborCheck 32369)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32369_10881 : (List.range' 10881 2).all (neighborCheck 32369)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32369 : (List.range' 32369 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32369 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 6 5 partners32369_10865 partners32369_10871)
    (checked_append 10876 5 2 partners32369_10876 partners32369_10881)))

theorem coverRun32369 : (List.range' 32369 1).all checkCoverage=true :=
  cornerCoverage32369
set_option maxRecDepth 20000 in
private theorem partners32370_6467 : (List.range' 6467 6).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6473 : (List.range' 6473 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6478 : (List.range' 6478 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6483 : (List.range' 6483 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6488 : (List.range' 6488 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6493 : (List.range' 6493 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6498 : (List.range' 6498 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6503 : (List.range' 6503 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6508 : (List.range' 6508 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6513 : (List.range' 6513 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6518 : (List.range' 6518 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6523 : (List.range' 6523 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6528 : (List.range' 6528 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6533 : (List.range' 6533 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6538 : (List.range' 6538 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6543 : (List.range' 6543 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6548 : (List.range' 6548 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6553 : (List.range' 6553 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6558 : (List.range' 6558 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6563 : (List.range' 6563 5).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32370_6568 : (List.range' 6568 2).all (neighborCheck 32370)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32370 : (List.range' 32370 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32370 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 11 15
        (checked_append 6467 6 5 partners32370_6467 partners32370_6473)
        (checked_append 6478 5 10
          partners32370_6478
          (checked_append 6483 5 5 partners32370_6483 partners32370_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32370_6493 partners32370_6498)
        (checked_append 6503 5 10
          partners32370_6503
          (checked_append 6508 5 5 partners32370_6508 partners32370_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32370_6518 partners32370_6523)
        (checked_append 6528 5 10
          partners32370_6528
          (checked_append 6533 5 5 partners32370_6533 partners32370_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32370_6543
          (checked_append 6548 5 5 partners32370_6548 partners32370_6553))
        (checked_append 6558 5 7
          partners32370_6558
          (checked_append 6563 5 2 partners32370_6563 partners32370_6568))))))

theorem coverRun32370 : (List.range' 32370 1).all checkCoverage=true :=
  cornerCoverage32370
theorem coverageStar59_9 (a : Nat) (lo : 32356≤a) (hi : a<32371) : checkCoverage a=true := by
  by_cases s32363 : a<32363
  ·
    by_cases s32357 : a<32357
    ·
      exact List.all_eq_true.mp coverRun32356 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32359 : a<32359
      ·
        exact List.all_eq_true.mp coverRun32357 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32359 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32369 : a<32369
    ·
      by_cases s32367 : a<32367
      ·
        exact List.all_eq_true.mp coverRun32363 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32367 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32370 : a<32370
      ·
        exact List.all_eq_true.mp coverRun32369 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
