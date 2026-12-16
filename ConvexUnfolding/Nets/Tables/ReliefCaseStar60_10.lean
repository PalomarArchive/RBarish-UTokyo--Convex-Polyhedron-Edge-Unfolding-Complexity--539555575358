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
private theorem cornerBlock32503 : (List.range' 32503 2).all checkCoverage=true := indexed_coverage_range 32503 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32505_11065 : (List.range' 11065 5).all (neighborCheck 32505)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32505_11070 : (List.range' 11070 5).all (neighborCheck 32505)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32505_11075 : (List.range' 11075 2).all (neighborCheck 32505)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32505 : (List.range' 32505 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32505 11065 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11065 5 7
    partners32505_11065
    (checked_append 11070 5 2 partners32505_11070 partners32505_11075)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32506 : (List.range' 32506 3).all checkCoverage=true := indexed_coverage_range 32506 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32503 : (List.range' 32503 6).all checkCoverage=true :=
  (checked_append 32503 2 4
    cornerBlock32503
    (checked_append 32505 1 3 cornerCoverage32505 cornerBlock32506))
set_option maxRecDepth 20000 in
theorem coverRun32509 : (List.range' 32509 5).all checkCoverage=true := indexed_coverage_range 32509 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32514_10865 : (List.range' 10865 6).all (neighborCheck 32514)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32514_10871 : (List.range' 10871 5).all (neighborCheck 32514)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32514_10876 : (List.range' 10876 5).all (neighborCheck 32514)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32514_10881 : (List.range' 10881 2).all (neighborCheck 32514)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32514 : (List.range' 32514 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32514 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 6 5 partners32514_10865 partners32514_10871)
    (checked_append 10876 5 2 partners32514_10876 partners32514_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32515 : (List.range' 32515 1).all checkCoverage=true := indexed_coverage_range 32515 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32514 : (List.range' 32514 2).all checkCoverage=true :=
  (checked_append 32514 1 1 cornerCoverage32514 cornerBlock32515)
set_option maxRecDepth 20000 in
private theorem cornerBlock32516 : (List.range' 32516 1).all checkCoverage=true := indexed_coverage_range 32516 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32517_10865 : (List.range' 10865 6).all (neighborCheck 32517)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32517_10871 : (List.range' 10871 5).all (neighborCheck 32517)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32517_10876 : (List.range' 10876 5).all (neighborCheck 32517)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32517_10881 : (List.range' 10881 2).all (neighborCheck 32517)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32517 : (List.range' 32517 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32517 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 6 5 partners32517_10865 partners32517_10871)
    (checked_append 10876 5 2 partners32517_10876 partners32517_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32518 : (List.range' 32518 1).all checkCoverage=true := indexed_coverage_range 32518 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32516 : (List.range' 32516 3).all checkCoverage=true :=
  (checked_append 32516 1 2
    cornerBlock32516
    (checked_append 32517 1 1 cornerCoverage32517 cornerBlock32518))
set_option maxRecDepth 20000 in
private theorem cornerBlock32519 : (List.range' 32519 1).all checkCoverage=true := indexed_coverage_range 32519 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32520_10865 : (List.range' 10865 5).all (neighborCheck 32520)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32520_10870 : (List.range' 10870 6).all (neighborCheck 32520)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32520_10876 : (List.range' 10876 5).all (neighborCheck 32520)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32520_10881 : (List.range' 10881 2).all (neighborCheck 32520)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32520 : (List.range' 32520 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32520 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 5 6 partners32520_10865 partners32520_10870)
    (checked_append 10876 5 2 partners32520_10876 partners32520_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32521 : (List.range' 32521 1).all checkCoverage=true := indexed_coverage_range 32521 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32519 : (List.range' 32519 3).all checkCoverage=true :=
  (checked_append 32519 1 2
    cornerBlock32519
    (checked_append 32520 1 1 cornerCoverage32520 cornerBlock32521))
set_option maxRecDepth 20000 in
private theorem cornerBlock32522 : (List.range' 32522 1).all checkCoverage=true := indexed_coverage_range 32522 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32523_10865 : (List.range' 10865 5).all (neighborCheck 32523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32523_10870 : (List.range' 10870 6).all (neighborCheck 32523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32523_10876 : (List.range' 10876 5).all (neighborCheck 32523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32523_10881 : (List.range' 10881 2).all (neighborCheck 32523)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32523 : (List.range' 32523 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32523 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 5 6 partners32523_10865 partners32523_10870)
    (checked_append 10876 5 2 partners32523_10876 partners32523_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32524 : (List.range' 32524 1).all checkCoverage=true := indexed_coverage_range 32524 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32522 : (List.range' 32522 3).all checkCoverage=true :=
  (checked_append 32522 1 2
    cornerBlock32522
    (checked_append 32523 1 1 cornerCoverage32523 cornerBlock32524))
set_option maxRecDepth 20000 in
private theorem cornerBlock32525 : (List.range' 32525 1).all checkCoverage=true := indexed_coverage_range 32525 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32526_10865 : (List.range' 10865 5).all (neighborCheck 32526)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32526_10870 : (List.range' 10870 6).all (neighborCheck 32526)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32526_10876 : (List.range' 10876 5).all (neighborCheck 32526)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32526_10881 : (List.range' 10881 2).all (neighborCheck 32526)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32526 : (List.range' 32526 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32526 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 5 6 partners32526_10865 partners32526_10870)
    (checked_append 10876 5 2 partners32526_10876 partners32526_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32527 : (List.range' 32527 2).all checkCoverage=true := indexed_coverage_range 32527 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32525 : (List.range' 32525 4).all checkCoverage=true :=
  (checked_append 32525 1 3
    cornerBlock32525
    (checked_append 32526 1 2 cornerCoverage32526 cornerBlock32527))
set_option maxRecDepth 20000 in
private theorem partners32529_10865 : (List.range' 10865 5).all (neighborCheck 32529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32529_10870 : (List.range' 10870 6).all (neighborCheck 32529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32529_10876 : (List.range' 10876 5).all (neighborCheck 32529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32529_10881 : (List.range' 10881 2).all (neighborCheck 32529)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32529 : (List.range' 32529 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32529 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 5 6 partners32529_10865 partners32529_10870)
    (checked_append 10876 5 2 partners32529_10876 partners32529_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32530 : (List.range' 32530 2).all checkCoverage=true := indexed_coverage_range 32530 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32529 : (List.range' 32529 3).all checkCoverage=true :=
  (checked_append 32529 1 2 cornerCoverage32529 cornerBlock32530)
set_option maxRecDepth 20000 in
private theorem partners32532_10865 : (List.range' 10865 5).all (neighborCheck 32532)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32532_10870 : (List.range' 10870 6).all (neighborCheck 32532)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32532_10876 : (List.range' 10876 5).all (neighborCheck 32532)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32532_10881 : (List.range' 10881 2).all (neighborCheck 32532)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32532 : (List.range' 32532 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32532 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 11 7
    (checked_append 10865 5 6 partners32532_10865 partners32532_10870)
    (checked_append 10876 5 2 partners32532_10876 partners32532_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32533 : (List.range' 32533 2).all checkCoverage=true := indexed_coverage_range 32533 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32532 : (List.range' 32532 3).all checkCoverage=true :=
  (checked_append 32532 1 2 cornerCoverage32532 cornerBlock32533)
set_option maxRecDepth 20000 in
private theorem partners32535_10865 : (List.range' 10865 5).all (neighborCheck 32535)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32535_10870 : (List.range' 10870 5).all (neighborCheck 32535)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32535_10875 : (List.range' 10875 6).all (neighborCheck 32535)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32535_10881 : (List.range' 10881 2).all (neighborCheck 32535)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32535 : (List.range' 32535 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32535 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 10 8
    (checked_append 10865 5 5 partners32535_10865 partners32535_10870)
    (checked_append 10875 6 2 partners32535_10875 partners32535_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32536 : (List.range' 32536 1).all checkCoverage=true := indexed_coverage_range 32536 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32535 : (List.range' 32535 2).all checkCoverage=true :=
  (checked_append 32535 1 1 cornerCoverage32535 cornerBlock32536)
set_option maxRecDepth 20000 in
private theorem cornerBlock32537 : (List.range' 32537 1).all checkCoverage=true := indexed_coverage_range 32537 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32538_10865 : (List.range' 10865 5).all (neighborCheck 32538)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32538_10870 : (List.range' 10870 5).all (neighborCheck 32538)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32538_10875 : (List.range' 10875 6).all (neighborCheck 32538)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32538_10881 : (List.range' 10881 2).all (neighborCheck 32538)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32538 : (List.range' 32538 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32538 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 10 8
    (checked_append 10865 5 5 partners32538_10865 partners32538_10870)
    (checked_append 10875 6 2 partners32538_10875 partners32538_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32539 : (List.range' 32539 1).all checkCoverage=true := indexed_coverage_range 32539 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32537 : (List.range' 32537 3).all checkCoverage=true :=
  (checked_append 32537 1 2
    cornerBlock32537
    (checked_append 32538 1 1 cornerCoverage32538 cornerBlock32539))
set_option maxRecDepth 20000 in
private theorem cornerBlock32540 : (List.range' 32540 1).all checkCoverage=true := indexed_coverage_range 32540 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32541_10865 : (List.range' 10865 5).all (neighborCheck 32541)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32541_10870 : (List.range' 10870 5).all (neighborCheck 32541)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32541_10875 : (List.range' 10875 6).all (neighborCheck 32541)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32541_10881 : (List.range' 10881 2).all (neighborCheck 32541)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32541 : (List.range' 32541 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32541 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 10 8
    (checked_append 10865 5 5 partners32541_10865 partners32541_10870)
    (checked_append 10875 6 2 partners32541_10875 partners32541_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32542 : (List.range' 32542 1).all checkCoverage=true := indexed_coverage_range 32542 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32540 : (List.range' 32540 3).all checkCoverage=true :=
  (checked_append 32540 1 2
    cornerBlock32540
    (checked_append 32541 1 1 cornerCoverage32541 cornerBlock32542))
set_option maxRecDepth 20000 in
private theorem cornerBlock32543 : (List.range' 32543 1).all checkCoverage=true := indexed_coverage_range 32543 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32544_10865 : (List.range' 10865 5).all (neighborCheck 32544)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32544_10870 : (List.range' 10870 5).all (neighborCheck 32544)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32544_10875 : (List.range' 10875 6).all (neighborCheck 32544)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32544_10881 : (List.range' 10881 2).all (neighborCheck 32544)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32544 : (List.range' 32544 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32544 10865 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10865 10 8
    (checked_append 10865 5 5 partners32544_10865 partners32544_10870)
    (checked_append 10875 6 2 partners32544_10875 partners32544_10881)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32545 : (List.range' 32545 2).all checkCoverage=true := indexed_coverage_range 32545 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32543 : (List.range' 32543 4).all checkCoverage=true :=
  (checked_append 32543 1 3
    cornerBlock32543
    (checked_append 32544 1 2 cornerCoverage32544 cornerBlock32545))
theorem coverageStar60_10 (a : Nat) (lo : 32503≤a) (hi : a<32547) : checkCoverage a=true := by
  by_cases s32525 : a<32525
  ·
    by_cases s32516 : a<32516
    ·
      by_cases s32509 : a<32509
      ·
        exact List.all_eq_true.mp coverRun32503 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32514 : a<32514
        ·
          exact List.all_eq_true.mp coverRun32509 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32514 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32519 : a<32519
      ·
        exact List.all_eq_true.mp coverRun32516 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32522 : a<32522
        ·
          exact List.all_eq_true.mp coverRun32519 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32522 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32535 : a<32535
    ·
      by_cases s32529 : a<32529
      ·
        exact List.all_eq_true.mp coverRun32525 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32532 : a<32532
        ·
          exact List.all_eq_true.mp coverRun32529 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32532 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32540 : a<32540
      ·
        by_cases s32537 : a<32537
        ·
          exact List.all_eq_true.mp coverRun32535 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32537 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32543 : a<32543
        ·
          exact List.all_eq_true.mp coverRun32540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32543 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
