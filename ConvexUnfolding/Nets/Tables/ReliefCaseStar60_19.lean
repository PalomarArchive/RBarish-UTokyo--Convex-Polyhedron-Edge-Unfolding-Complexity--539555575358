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
private theorem partners32782_12714 : (List.range' 12714 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12719 : (List.range' 12719 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12724 : (List.range' 12724 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12729 : (List.range' 12729 6).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12735 : (List.range' 12735 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12740 : (List.range' 12740 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12745 : (List.range' 12745 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12750 : (List.range' 12750 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12755 : (List.range' 12755 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12760 : (List.range' 12760 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12765 : (List.range' 12765 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12770 : (List.range' 12770 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12775 : (List.range' 12775 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12780 : (List.range' 12780 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12785 : (List.range' 12785 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12790 : (List.range' 12790 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12795 : (List.range' 12795 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12800 : (List.range' 12800 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12805 : (List.range' 12805 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12810 : (List.range' 12810 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12815 : (List.range' 12815 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12820 : (List.range' 12820 5).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32782_12825 : (List.range' 12825 2).all (neighborCheck 32782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32782 : (List.range' 32782 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32782 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 56 57
    (checked_append 12714 26 30
      (checked_append 12714 10 16
        (checked_append 12714 5 5 partners32782_12714 partners32782_12719)
        (checked_append 12724 5 11
          partners32782_12724
          (checked_append 12729 6 5 partners32782_12729 partners32782_12735)))
      (checked_append 12740 15 15
        (checked_append 12740 5 10
          partners32782_12740
          (checked_append 12745 5 5 partners32782_12745 partners32782_12750))
        (checked_append 12755 5 10
          partners32782_12755
          (checked_append 12760 5 5 partners32782_12760 partners32782_12765))))
    (checked_append 12770 30 27
      (checked_append 12770 15 15
        (checked_append 12770 5 10
          partners32782_12770
          (checked_append 12775 5 5 partners32782_12775 partners32782_12780))
        (checked_append 12785 5 10
          partners32782_12785
          (checked_append 12790 5 5 partners32782_12790 partners32782_12795)))
      (checked_append 12800 15 12
        (checked_append 12800 5 10
          partners32782_12800
          (checked_append 12805 5 5 partners32782_12805 partners32782_12810))
        (checked_append 12815 5 7
          partners32782_12815
          (checked_append 12820 5 2 partners32782_12820 partners32782_12825))))))

theorem coverRun32782 : (List.range' 32782 1).all checkCoverage=true :=
  cornerCoverage32782
set_option maxRecDepth 20000 in
private theorem partners32783_14052 : (List.range' 14052 6).all (neighborCheck 32783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32783_14058 : (List.range' 14058 5).all (neighborCheck 32783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32783_14063 : (List.range' 14063 5).all (neighborCheck 32783)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32783 : (List.range' 32783 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32783 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 6 10
    partners32783_14052
    (checked_append 14058 5 5 partners32783_14058 partners32783_14063)))

set_option maxRecDepth 20000 in
private theorem partners32784_14831 : (List.range' 14831 6).all (neighborCheck 32784)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32784_14837 : (List.range' 14837 5).all (neighborCheck 32784)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32784_14842 : (List.range' 14842 1).all (neighborCheck 32784)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32784 : (List.range' 32784 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32784 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 6 6
    partners32784_14831
    (checked_append 14837 5 1 partners32784_14837 partners32784_14842)))

theorem coverRun32783 : (List.range' 32783 2).all checkCoverage=true :=
  (checked_append 32783 1 1 cornerCoverage32783 cornerCoverage32784)
set_option maxRecDepth 20000 in
private theorem partners32785_14052 : (List.range' 14052 6).all (neighborCheck 32785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32785_14058 : (List.range' 14058 5).all (neighborCheck 32785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32785_14063 : (List.range' 14063 5).all (neighborCheck 32785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32785 : (List.range' 32785 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32785 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 6 10
    partners32785_14052
    (checked_append 14058 5 5 partners32785_14058 partners32785_14063)))

set_option maxRecDepth 20000 in
private theorem partners32786_14240 : (List.range' 14240 6).all (neighborCheck 32786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32786_14246 : (List.range' 14246 5).all (neighborCheck 32786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32786_14251 : (List.range' 14251 1).all (neighborCheck 32786)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32786 : (List.range' 32786 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32786 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 6 6
    partners32786_14240
    (checked_append 14246 5 1 partners32786_14246 partners32786_14251)))

theorem coverRun32785 : (List.range' 32785 2).all checkCoverage=true :=
  (checked_append 32785 1 1 cornerCoverage32785 cornerCoverage32786)
set_option maxRecDepth 20000 in
private theorem partners32787_14831 : (List.range' 14831 5).all (neighborCheck 32787)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32787_14836 : (List.range' 14836 6).all (neighborCheck 32787)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32787_14842 : (List.range' 14842 1).all (neighborCheck 32787)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32787 : (List.range' 32787 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32787 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 5 7
    partners32787_14831
    (checked_append 14836 6 1 partners32787_14836 partners32787_14842)))

set_option maxRecDepth 20000 in
private theorem partners32788_14240 : (List.range' 14240 6).all (neighborCheck 32788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32788_14246 : (List.range' 14246 5).all (neighborCheck 32788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32788_14251 : (List.range' 14251 1).all (neighborCheck 32788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32788 : (List.range' 32788 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32788 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 6 6
    partners32788_14240
    (checked_append 14246 5 1 partners32788_14246 partners32788_14251)))

theorem coverRun32787 : (List.range' 32787 2).all checkCoverage=true :=
  (checked_append 32787 1 1 cornerCoverage32787 cornerCoverage32788)
set_option maxRecDepth 20000 in
private theorem partners32789_14387 : (List.range' 14387 6).all (neighborCheck 32789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32789_14393 : (List.range' 14393 5).all (neighborCheck 32789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32789_14398 : (List.range' 14398 5).all (neighborCheck 32789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32789_14403 : (List.range' 14403 2).all (neighborCheck 32789)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32789 : (List.range' 32789 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32789 14387 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14387 11 7
    (checked_append 14387 6 5 partners32789_14387 partners32789_14393)
    (checked_append 14398 5 2 partners32789_14398 partners32789_14403)))

theorem coverRun32789 : (List.range' 32789 1).all checkCoverage=true :=
  cornerCoverage32789
set_option maxRecDepth 20000 in
private theorem partners32790_14831 : (List.range' 14831 5).all (neighborCheck 32790)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32790_14836 : (List.range' 14836 6).all (neighborCheck 32790)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32790_14842 : (List.range' 14842 1).all (neighborCheck 32790)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32790 : (List.range' 32790 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32790 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 5 7
    partners32790_14831
    (checked_append 14836 6 1 partners32790_14836 partners32790_14842)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32791 : (List.range' 32791 2).all checkCoverage=true := indexed_coverage_range 32791 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32790 : (List.range' 32790 3).all checkCoverage=true :=
  (checked_append 32790 1 2 cornerCoverage32790 cornerBlock32791)
set_option maxRecDepth 20000 in
private theorem partners32793_14831 : (List.range' 14831 5).all (neighborCheck 32793)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32793_14836 : (List.range' 14836 6).all (neighborCheck 32793)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32793_14842 : (List.range' 14842 1).all (neighborCheck 32793)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32793 : (List.range' 32793 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32793 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 5 7
    partners32793_14831
    (checked_append 14836 6 1 partners32793_14836 partners32793_14842)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32794 : (List.range' 32794 2).all checkCoverage=true := indexed_coverage_range 32794 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32793 : (List.range' 32793 3).all checkCoverage=true :=
  (checked_append 32793 1 2 cornerCoverage32793 cornerBlock32794)
set_option maxRecDepth 20000 in
private theorem partners32796_14831 : (List.range' 14831 5).all (neighborCheck 32796)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32796_14836 : (List.range' 14836 6).all (neighborCheck 32796)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32796_14842 : (List.range' 14842 1).all (neighborCheck 32796)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32796 : (List.range' 32796 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32796 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 5 7
    partners32796_14831
    (checked_append 14836 6 1 partners32796_14836 partners32796_14842)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32797 : (List.range' 32797 2).all checkCoverage=true := indexed_coverage_range 32797 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32796 : (List.range' 32796 3).all checkCoverage=true :=
  (checked_append 32796 1 2 cornerCoverage32796 cornerBlock32797)
set_option maxRecDepth 20000 in
private theorem partners32799_14831 : (List.range' 14831 5).all (neighborCheck 32799)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32799_14836 : (List.range' 14836 6).all (neighborCheck 32799)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32799_14842 : (List.range' 14842 1).all (neighborCheck 32799)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32799 : (List.range' 32799 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32799 14831 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14831 5 7
    partners32799_14831
    (checked_append 14836 6 1 partners32799_14836 partners32799_14842)))

theorem coverRun32799 : (List.range' 32799 1).all checkCoverage=true :=
  cornerCoverage32799
set_option maxRecDepth 20000 in
private theorem partners32800_14387 : (List.range' 14387 6).all (neighborCheck 32800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32800_14393 : (List.range' 14393 5).all (neighborCheck 32800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32800_14398 : (List.range' 14398 5).all (neighborCheck 32800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32800_14403 : (List.range' 14403 2).all (neighborCheck 32800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32800 : (List.range' 32800 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32800 14387 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14387 11 7
    (checked_append 14387 6 5 partners32800_14387 partners32800_14393)
    (checked_append 14398 5 2 partners32800_14398 partners32800_14403)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32801 : (List.range' 32801 1).all checkCoverage=true := indexed_coverage_range 32801 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32800 : (List.range' 32800 2).all checkCoverage=true :=
  (checked_append 32800 1 1 cornerCoverage32800 cornerBlock32801)
theorem coverageStar60_19 (a : Nat) (lo : 32782≤a) (hi : a<32802) : checkCoverage a=true := by
  by_cases s32790 : a<32790
  ·
    by_cases s32785 : a<32785
    ·
      by_cases s32783 : a<32783
      ·
        exact List.all_eq_true.mp coverRun32782 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32783 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32787 : a<32787
      ·
        exact List.all_eq_true.mp coverRun32785 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32789 : a<32789
        ·
          exact List.all_eq_true.mp coverRun32787 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32789 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32796 : a<32796
    ·
      by_cases s32793 : a<32793
      ·
        exact List.all_eq_true.mp coverRun32790 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32793 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32799 : a<32799
      ·
        exact List.all_eq_true.mp coverRun32796 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32800 : a<32800
        ·
          exact List.all_eq_true.mp coverRun32799 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
