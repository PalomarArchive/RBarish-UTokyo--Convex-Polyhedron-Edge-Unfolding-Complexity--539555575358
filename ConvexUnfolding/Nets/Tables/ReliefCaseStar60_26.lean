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
private theorem partners32850_12714 : (List.range' 12714 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12719 : (List.range' 12719 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12724 : (List.range' 12724 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12729 : (List.range' 12729 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12734 : (List.range' 12734 6).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12740 : (List.range' 12740 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12745 : (List.range' 12745 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12750 : (List.range' 12750 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12755 : (List.range' 12755 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12760 : (List.range' 12760 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12765 : (List.range' 12765 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12770 : (List.range' 12770 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12775 : (List.range' 12775 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12780 : (List.range' 12780 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12785 : (List.range' 12785 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12790 : (List.range' 12790 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12795 : (List.range' 12795 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12800 : (List.range' 12800 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12805 : (List.range' 12805 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12810 : (List.range' 12810 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12815 : (List.range' 12815 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12820 : (List.range' 12820 5).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32850_12825 : (List.range' 12825 2).all (neighborCheck 32850)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32850 : (List.range' 32850 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32850 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32850_12714 partners32850_12719)
        (checked_append 12724 5 11
          partners32850_12724
          (checked_append 12729 5 6 partners32850_12729 partners32850_12734)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32850_12740
          (checked_append 12745 5 5 partners32850_12745 partners32850_12750))
        (checked_append 12755 5 10
          partners32850_12755
          (checked_append 12760 5 5 partners32850_12760 partners32850_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32850_12770
          (checked_append 12775 5 5 partners32850_12775 partners32850_12780))
        (checked_append 12785 5 10
          partners32850_12785
          (checked_append 12790 5 5 partners32850_12790 partners32850_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32850_12800
          (checked_append 12805 5 5 partners32850_12805 partners32850_12810))
        (checked_append 12815 5 7
          partners32850_12815
          (checked_append 12820 5 2 partners32850_12820 partners32850_12825))))))

theorem coverRun32850 : (List.range' 32850 1).all checkCoverage=true :=
  cornerCoverage32850
set_option maxRecDepth 20000 in
private theorem partners32851_13808 : (List.range' 13808 6).all (neighborCheck 32851)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32851_13814 : (List.range' 13814 5).all (neighborCheck 32851)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32851_13819 : (List.range' 13819 5).all (neighborCheck 32851)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32851_13824 : (List.range' 13824 2).all (neighborCheck 32851)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32851 : (List.range' 32851 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32851 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 6 5 partners32851_13808 partners32851_13814)
    (checked_append 13819 5 2 partners32851_13819 partners32851_13824)))

theorem coverRun32851 : (List.range' 32851 1).all checkCoverage=true :=
  cornerCoverage32851
set_option maxRecDepth 20000 in
private theorem partners32852_14097 : (List.range' 14097 6).all (neighborCheck 32852)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32852_14103 : (List.range' 14103 5).all (neighborCheck 32852)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32852_14108 : (List.range' 14108 2).all (neighborCheck 32852)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32852 : (List.range' 32852 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32852 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 6 7
    partners32852_14097
    (checked_append 14103 5 2 partners32852_14103 partners32852_14108)))

theorem coverRun32852 : (List.range' 32852 1).all checkCoverage=true :=
  cornerCoverage32852
set_option maxRecDepth 20000 in
private theorem partners32853_12714 : (List.range' 12714 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12719 : (List.range' 12719 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12724 : (List.range' 12724 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12729 : (List.range' 12729 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12734 : (List.range' 12734 6).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12740 : (List.range' 12740 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12745 : (List.range' 12745 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12750 : (List.range' 12750 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12755 : (List.range' 12755 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12760 : (List.range' 12760 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12765 : (List.range' 12765 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12770 : (List.range' 12770 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12775 : (List.range' 12775 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12780 : (List.range' 12780 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12785 : (List.range' 12785 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12790 : (List.range' 12790 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12795 : (List.range' 12795 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12800 : (List.range' 12800 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12805 : (List.range' 12805 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12810 : (List.range' 12810 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12815 : (List.range' 12815 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12820 : (List.range' 12820 5).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32853_12825 : (List.range' 12825 2).all (neighborCheck 32853)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32853 : (List.range' 32853 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32853 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32853_12714 partners32853_12719)
        (checked_append 12724 5 11
          partners32853_12724
          (checked_append 12729 5 6 partners32853_12729 partners32853_12734)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32853_12740
          (checked_append 12745 5 5 partners32853_12745 partners32853_12750))
        (checked_append 12755 5 10
          partners32853_12755
          (checked_append 12760 5 5 partners32853_12760 partners32853_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32853_12770
          (checked_append 12775 5 5 partners32853_12775 partners32853_12780))
        (checked_append 12785 5 10
          partners32853_12785
          (checked_append 12790 5 5 partners32853_12790 partners32853_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32853_12800
          (checked_append 12805 5 5 partners32853_12805 partners32853_12810))
        (checked_append 12815 5 7
          partners32853_12815
          (checked_append 12820 5 2 partners32853_12820 partners32853_12825))))))

theorem coverRun32853 : (List.range' 32853 1).all checkCoverage=true :=
  cornerCoverage32853
set_option maxRecDepth 20000 in
private theorem partners32854_14097 : (List.range' 14097 6).all (neighborCheck 32854)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32854_14103 : (List.range' 14103 5).all (neighborCheck 32854)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32854_14108 : (List.range' 14108 2).all (neighborCheck 32854)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32854 : (List.range' 32854 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32854 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 6 7
    partners32854_14097
    (checked_append 14103 5 2 partners32854_14103 partners32854_14108)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32855 : (List.range' 32855 1).all checkCoverage=true := indexed_coverage_range 32855 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32854 : (List.range' 32854 2).all checkCoverage=true :=
  (checked_append 32854 1 1 cornerCoverage32854 cornerBlock32855)
theorem coverageStar60_26 (a : Nat) (lo : 32850≤a) (hi : a<32856) : checkCoverage a=true := by
  by_cases s32852 : a<32852
  ·
    by_cases s32851 : a<32851
    ·
      exact List.all_eq_true.mp coverRun32850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun32851 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32853 : a<32853
    ·
      exact List.all_eq_true.mp coverRun32852 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32854 : a<32854
      ·
        exact List.all_eq_true.mp coverRun32853 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32854 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
