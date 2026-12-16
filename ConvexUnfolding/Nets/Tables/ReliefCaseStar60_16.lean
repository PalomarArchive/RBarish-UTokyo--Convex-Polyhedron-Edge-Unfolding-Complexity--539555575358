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
private theorem partners32763_6467 : (List.range' 6467 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6472 : (List.range' 6472 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6477 : (List.range' 6477 6).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6483 : (List.range' 6483 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6488 : (List.range' 6488 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6493 : (List.range' 6493 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6498 : (List.range' 6498 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6503 : (List.range' 6503 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6508 : (List.range' 6508 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6513 : (List.range' 6513 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6518 : (List.range' 6518 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6523 : (List.range' 6523 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6528 : (List.range' 6528 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6533 : (List.range' 6533 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6538 : (List.range' 6538 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6543 : (List.range' 6543 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6548 : (List.range' 6548 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6553 : (List.range' 6553 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6558 : (List.range' 6558 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6563 : (List.range' 6563 5).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32763_6568 : (List.range' 6568 2).all (neighborCheck 32763)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32763 : (List.range' 32763 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32763 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 51 52
    (checked_append 6467 26 25
      (checked_append 6467 10 16
        (checked_append 6467 5 5 partners32763_6467 partners32763_6472)
        (checked_append 6477 6 10
          partners32763_6477
          (checked_append 6483 5 5 partners32763_6483 partners32763_6488)))
      (checked_append 6493 10 15
        (checked_append 6493 5 5 partners32763_6493 partners32763_6498)
        (checked_append 6503 5 10
          partners32763_6503
          (checked_append 6508 5 5 partners32763_6508 partners32763_6513))))
    (checked_append 6518 25 27
      (checked_append 6518 10 15
        (checked_append 6518 5 5 partners32763_6518 partners32763_6523)
        (checked_append 6528 5 10
          partners32763_6528
          (checked_append 6533 5 5 partners32763_6533 partners32763_6538)))
      (checked_append 6543 15 12
        (checked_append 6543 5 10
          partners32763_6543
          (checked_append 6548 5 5 partners32763_6548 partners32763_6553))
        (checked_append 6558 5 7
          partners32763_6558
          (checked_append 6563 5 2 partners32763_6563 partners32763_6568))))))

theorem coverRun32763 : (List.range' 32763 1).all checkCoverage=true :=
  cornerCoverage32763
set_option maxRecDepth 20000 in
private theorem partners32764_9535 : (List.range' 9535 5).all (neighborCheck 32764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32764_9540 : (List.range' 9540 6).all (neighborCheck 32764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32764_9546 : (List.range' 9546 1).all (neighborCheck 32764)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32764 : (List.range' 32764 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32764 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 5 7
    partners32764_9535
    (checked_append 9540 6 1 partners32764_9540 partners32764_9546)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32765 : (List.range' 32765 1).all checkCoverage=true := indexed_coverage_range 32765 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32766_9535 : (List.range' 9535 5).all (neighborCheck 32766)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32766_9540 : (List.range' 9540 6).all (neighborCheck 32766)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32766_9546 : (List.range' 9546 1).all (neighborCheck 32766)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32766 : (List.range' 32766 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32766 9535 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9535 5 7
    partners32766_9535
    (checked_append 9540 6 1 partners32766_9540 partners32766_9546)))

theorem coverRun32764 : (List.range' 32764 3).all checkCoverage=true :=
  (checked_append 32764 1 2
    cornerCoverage32764
    (checked_append 32765 1 1 cornerBlock32765 cornerCoverage32766))
set_option maxRecDepth 20000 in
private theorem partners32767_12714 : (List.range' 12714 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12719 : (List.range' 12719 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12724 : (List.range' 12724 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12729 : (List.range' 12729 6).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12735 : (List.range' 12735 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12740 : (List.range' 12740 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12745 : (List.range' 12745 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12750 : (List.range' 12750 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12755 : (List.range' 12755 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12760 : (List.range' 12760 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12765 : (List.range' 12765 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12770 : (List.range' 12770 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12775 : (List.range' 12775 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12780 : (List.range' 12780 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12785 : (List.range' 12785 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12790 : (List.range' 12790 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12795 : (List.range' 12795 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12800 : (List.range' 12800 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12805 : (List.range' 12805 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12810 : (List.range' 12810 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12815 : (List.range' 12815 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12820 : (List.range' 12820 5).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32767_12825 : (List.range' 12825 2).all (neighborCheck 32767)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32767 : (List.range' 32767 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32767 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32767_12714 partners32767_12719)
        (checked_append 12724 5 11
          partners32767_12724
          (checked_append 12729 6 5 partners32767_12729 partners32767_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32767_12740
          (checked_append 12745 5 5 partners32767_12745 partners32767_12750))
        (checked_append 12755 5 10
          partners32767_12755
          (checked_append 12760 5 5 partners32767_12760 partners32767_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32767_12770
          (checked_append 12775 5 5 partners32767_12775 partners32767_12780))
        (checked_append 12785 5 10
          partners32767_12785
          (checked_append 12790 5 5 partners32767_12790 partners32767_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32767_12800
          (checked_append 12805 5 5 partners32767_12805 partners32767_12810))
        (checked_append 12815 5 7
          partners32767_12815
          (checked_append 12820 5 2 partners32767_12820 partners32767_12825))))))

theorem coverRun32767 : (List.range' 32767 1).all checkCoverage=true :=
  cornerCoverage32767
set_option maxRecDepth 20000 in
private theorem partners32768_14831 : (List.range' 14831 6).all (neighborCheck 32768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32768_14837 : (List.range' 14837 5).all (neighborCheck 32768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32768_14842 : (List.range' 14842 1).all (neighborCheck 32768)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32768 : (List.range' 32768 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32768 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 6 6
    partners32768_14831
    (checked_append 14837 5 1 partners32768_14837 partners32768_14842)))

set_option maxRecDepth 20000 in
private theorem partners32769_14831 : (List.range' 14831 6).all (neighborCheck 32769)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32769_14837 : (List.range' 14837 5).all (neighborCheck 32769)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32769_14842 : (List.range' 14842 1).all (neighborCheck 32769)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32769 : (List.range' 32769 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32769 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 6 6
    partners32769_14831
    (checked_append 14837 5 1 partners32769_14837 partners32769_14842)))

theorem coverRun32768 : (List.range' 32768 2).all checkCoverage=true :=
  (checked_append 32768 1 1 cornerCoverage32768 cornerCoverage32769)
theorem coverageStar60_16 (a : Nat) (lo : 32763≤a) (hi : a<32770) : checkCoverage a=true := by
  by_cases s32767 : a<32767
  ·
    by_cases s32764 : a<32764
    ·
      exact List.all_eq_true.mp coverRun32763 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32768 : a<32768
    ·
      exact List.all_eq_true.mp coverRun32767 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
