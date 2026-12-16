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
theorem coverRun32715 : (List.range' 32715 9).all checkCoverage=true := indexed_coverage_range 32715 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32724 : (List.range' 32724 9).all checkCoverage=true := indexed_coverage_range 32724 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32733 : (List.range' 32733 9).all checkCoverage=true := indexed_coverage_range 32733 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32742 : (List.range' 32742 9).all checkCoverage=true := indexed_coverage_range 32742 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32751 : (List.range' 32751 6).all checkCoverage=true := indexed_coverage_range 32751 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32757_9535 : (List.range' 9535 5).all (neighborCheck 32757)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32757_9540 : (List.range' 9540 6).all (neighborCheck 32757)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32757_9546 : (List.range' 9546 1).all (neighborCheck 32757)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32757 : (List.range' 32757 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32757 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 5 7
    partners32757_9535
    (checked_append 9540 6 1 partners32757_9540 partners32757_9546)))

theorem coverRun32757 : (List.range' 32757 1).all checkCoverage=true :=
  cornerCoverage32757
set_option maxRecDepth 20000 in
private theorem partners32758_9513 : (List.range' 9513 6).all (neighborCheck 32758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32758_9519 : (List.range' 9519 5).all (neighborCheck 32758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32758_9524 : (List.range' 9524 5).all (neighborCheck 32758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32758_9529 : (List.range' 9529 3).all (neighborCheck 32758)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32758 : (List.range' 32758 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32758 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 6 5 partners32758_9513 partners32758_9519)
    (checked_append 9524 5 3 partners32758_9524 partners32758_9529)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32759 : (List.range' 32759 1).all checkCoverage=true := indexed_coverage_range 32759 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32758 : (List.range' 32758 2).all checkCoverage=true :=
  (checked_append 32758 1 1 cornerCoverage32758 cornerBlock32759)
set_option maxRecDepth 20000 in
private theorem partners32760_9513 : (List.range' 9513 6).all (neighborCheck 32760)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32760_9519 : (List.range' 9519 5).all (neighborCheck 32760)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32760_9524 : (List.range' 9524 5).all (neighborCheck 32760)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32760_9529 : (List.range' 9529 3).all (neighborCheck 32760)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32760 : (List.range' 32760 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32760 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 6 5 partners32760_9513 partners32760_9519)
    (checked_append 9524 5 3 partners32760_9524 partners32760_9529)))

theorem coverRun32760 : (List.range' 32760 1).all checkCoverage=true :=
  cornerCoverage32760
set_option maxRecDepth 20000 in
private theorem partners32761_6467 : (List.range' 6467 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6472 : (List.range' 6472 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6477 : (List.range' 6477 6).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6483 : (List.range' 6483 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6488 : (List.range' 6488 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6493 : (List.range' 6493 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6498 : (List.range' 6498 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6503 : (List.range' 6503 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6508 : (List.range' 6508 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6513 : (List.range' 6513 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6518 : (List.range' 6518 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6523 : (List.range' 6523 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6528 : (List.range' 6528 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6533 : (List.range' 6533 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6538 : (List.range' 6538 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6543 : (List.range' 6543 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6548 : (List.range' 6548 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6553 : (List.range' 6553 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6558 : (List.range' 6558 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6563 : (List.range' 6563 5).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32761_6568 : (List.range' 6568 2).all (neighborCheck 32761)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32761 : (List.range' 32761 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32761 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners32761_6467 partners32761_6472)
        (checked_append 6477 6 10
          partners32761_6477
          (checked_append 6483 5 5 partners32761_6483 partners32761_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32761_6493 partners32761_6498)
        (checked_append 6503 5 10
          partners32761_6503
          (checked_append 6508 5 5 partners32761_6508 partners32761_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32761_6518 partners32761_6523)
        (checked_append 6528 5 10
          partners32761_6528
          (checked_append 6533 5 5 partners32761_6533 partners32761_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32761_6543
          (checked_append 6548 5 5 partners32761_6548 partners32761_6553))
        (checked_append 6558 5 7
          partners32761_6558
          (checked_append 6563 5 2 partners32761_6563 partners32761_6568))))))

theorem coverRun32761 : (List.range' 32761 1).all checkCoverage=true :=
  cornerCoverage32761
set_option maxRecDepth 20000 in
theorem coverRun32762 : (List.range' 32762 1).all checkCoverage=true := indexed_coverage_range 32762 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar60_15 (a : Nat) (lo : 32715≤a) (hi : a<32763) : checkCoverage a=true := by
  by_cases s32757 : a<32757
  ·
    by_cases s32733 : a<32733
    ·
      by_cases s32724 : a<32724
      ·
        exact List.all_eq_true.mp coverRun32715 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32724 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32742 : a<32742
      ·
        exact List.all_eq_true.mp coverRun32733 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32751 : a<32751
        ·
          exact List.all_eq_true.mp coverRun32742 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32751 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32760 : a<32760
    ·
      by_cases s32758 : a<32758
      ·
        exact List.all_eq_true.mp coverRun32757 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32758 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32761 : a<32761
      ·
        exact List.all_eq_true.mp coverRun32760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32762 : a<32762
        ·
          exact List.all_eq_true.mp coverRun32761 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32762 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
