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
private theorem partners32856_12714 : (List.range' 12714 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12719 : (List.range' 12719 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12724 : (List.range' 12724 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12729 : (List.range' 12729 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12734 : (List.range' 12734 6).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12740 : (List.range' 12740 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12745 : (List.range' 12745 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12750 : (List.range' 12750 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12755 : (List.range' 12755 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12760 : (List.range' 12760 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12765 : (List.range' 12765 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12770 : (List.range' 12770 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12775 : (List.range' 12775 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12780 : (List.range' 12780 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12785 : (List.range' 12785 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12790 : (List.range' 12790 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12795 : (List.range' 12795 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12800 : (List.range' 12800 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12805 : (List.range' 12805 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12810 : (List.range' 12810 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12815 : (List.range' 12815 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12820 : (List.range' 12820 5).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32856_12825 : (List.range' 12825 2).all (neighborCheck 32856)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32856 : (List.range' 32856 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32856 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32856_12714 partners32856_12719)
        (checked_append 12724 5 11
          partners32856_12724
          (checked_append 12729 5 6 partners32856_12729 partners32856_12734)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32856_12740
          (checked_append 12745 5 5 partners32856_12745 partners32856_12750))
        (checked_append 12755 5 10
          partners32856_12755
          (checked_append 12760 5 5 partners32856_12760 partners32856_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32856_12770
          (checked_append 12775 5 5 partners32856_12775 partners32856_12780))
        (checked_append 12785 5 10
          partners32856_12785
          (checked_append 12790 5 5 partners32856_12790 partners32856_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32856_12800
          (checked_append 12805 5 5 partners32856_12805 partners32856_12810))
        (checked_append 12815 5 7
          partners32856_12815
          (checked_append 12820 5 2 partners32856_12820 partners32856_12825))))))

theorem coverRun32856 : (List.range' 32856 1).all checkCoverage=true :=
  cornerCoverage32856
set_option maxRecDepth 20000 in
theorem coverRun32857 : (List.range' 32857 2).all checkCoverage=true := indexed_coverage_range 32857 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32859_12714 : (List.range' 12714 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12719 : (List.range' 12719 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12724 : (List.range' 12724 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12729 : (List.range' 12729 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12734 : (List.range' 12734 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12739 : (List.range' 12739 6).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12745 : (List.range' 12745 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12750 : (List.range' 12750 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12755 : (List.range' 12755 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12760 : (List.range' 12760 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12765 : (List.range' 12765 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12770 : (List.range' 12770 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12775 : (List.range' 12775 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12780 : (List.range' 12780 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12785 : (List.range' 12785 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12790 : (List.range' 12790 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12795 : (List.range' 12795 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12800 : (List.range' 12800 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12805 : (List.range' 12805 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12810 : (List.range' 12810 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12815 : (List.range' 12815 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12820 : (List.range' 12820 5).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32859_12825 : (List.range' 12825 2).all (neighborCheck 32859)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32859 : (List.range' 32859 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32859 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 25 31
      (checked_append 12714 10 15
        (checked_append 12714 5 5 partners32859_12714 partners32859_12719)
        (checked_append 12724 5 10
          partners32859_12724
          (checked_append 12729 5 5 partners32859_12729 partners32859_12734)))
      (checked_append 12739 16 15
        (checked_append 12739 6 10
          partners32859_12739
          (checked_append 12745 5 5 partners32859_12745 partners32859_12750))
        (checked_append 12755 5 10
          partners32859_12755
          (checked_append 12760 5 5 partners32859_12760 partners32859_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32859_12770
          (checked_append 12775 5 5 partners32859_12775 partners32859_12780))
        (checked_append 12785 5 10
          partners32859_12785
          (checked_append 12790 5 5 partners32859_12790 partners32859_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32859_12800
          (checked_append 12805 5 5 partners32859_12805 partners32859_12810))
        (checked_append 12815 5 7
          partners32859_12815
          (checked_append 12820 5 2 partners32859_12820 partners32859_12825))))))

theorem coverRun32859 : (List.range' 32859 1).all checkCoverage=true :=
  cornerCoverage32859
set_option maxRecDepth 20000 in
private theorem cornerBlock32860 : (List.range' 32860 1).all checkCoverage=true := indexed_coverage_range 32860 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32861_13808 : (List.range' 13808 6).all (neighborCheck 32861)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32861_13814 : (List.range' 13814 5).all (neighborCheck 32861)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32861_13819 : (List.range' 13819 5).all (neighborCheck 32861)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32861_13824 : (List.range' 13824 2).all (neighborCheck 32861)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32861 : (List.range' 32861 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32861 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 6 5 partners32861_13808 partners32861_13814)
    (checked_append 13819 5 2 partners32861_13819 partners32861_13824)))

theorem coverRun32860 : (List.range' 32860 2).all checkCoverage=true :=
  (checked_append 32860 1 1 cornerBlock32860 cornerCoverage32861)
theorem coverageStar60_27 (a : Nat) (lo : 32856≤a) (hi : a<32862) : checkCoverage a=true := by
  by_cases s32859 : a<32859
  ·
    by_cases s32857 : a<32857
    ·
      exact List.all_eq_true.mp coverRun32856 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32857 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32860 : a<32860
    ·
      exact List.all_eq_true.mp coverRun32859 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
