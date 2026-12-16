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
private theorem partners33795_7829 : (List.range' 7829 5).all (neighborCheck 33795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33795_7834 : (List.range' 7834 6).all (neighborCheck 33795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33795_7840 : (List.range' 7840 5).all (neighborCheck 33795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33795_7845 : (List.range' 7845 2).all (neighborCheck 33795)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33795 : (List.range' 33795 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33795 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 5 6 partners33795_7829 partners33795_7834)
    (checked_append 7840 5 2 partners33795_7840 partners33795_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33796 : (List.range' 33796 2).all checkCoverage=true := indexed_coverage_range 33796 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33795 : (List.range' 33795 3).all checkCoverage=true :=
  (checked_append 33795 1 2 cornerCoverage33795 cornerBlock33796)
set_option maxRecDepth 20000 in
private theorem partners33798_7829 : (List.range' 7829 5).all (neighborCheck 33798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33798_7834 : (List.range' 7834 6).all (neighborCheck 33798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33798_7840 : (List.range' 7840 5).all (neighborCheck 33798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33798_7845 : (List.range' 7845 2).all (neighborCheck 33798)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33798 : (List.range' 33798 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33798 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 5 6 partners33798_7829 partners33798_7834)
    (checked_append 7840 5 2 partners33798_7840 partners33798_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33799 : (List.range' 33799 2).all checkCoverage=true := indexed_coverage_range 33799 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33798 : (List.range' 33798 3).all checkCoverage=true :=
  (checked_append 33798 1 2 cornerCoverage33798 cornerBlock33799)
set_option maxRecDepth 20000 in
private theorem partners33801_7829 : (List.range' 7829 5).all (neighborCheck 33801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33801_7834 : (List.range' 7834 6).all (neighborCheck 33801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33801_7840 : (List.range' 7840 5).all (neighborCheck 33801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33801_7845 : (List.range' 7845 2).all (neighborCheck 33801)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33801 : (List.range' 33801 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33801 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 5 6 partners33801_7829 partners33801_7834)
    (checked_append 7840 5 2 partners33801_7840 partners33801_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33802 : (List.range' 33802 2).all checkCoverage=true := indexed_coverage_range 33802 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33801 : (List.range' 33801 3).all checkCoverage=true :=
  (checked_append 33801 1 2 cornerCoverage33801 cornerBlock33802)
set_option maxRecDepth 20000 in
private theorem partners33804_7829 : (List.range' 7829 5).all (neighborCheck 33804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33804_7834 : (List.range' 7834 6).all (neighborCheck 33804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33804_7840 : (List.range' 7840 5).all (neighborCheck 33804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33804_7845 : (List.range' 7845 2).all (neighborCheck 33804)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33804 : (List.range' 33804 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33804 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 11 7
    (checked_append 7829 5 6 partners33804_7829 partners33804_7834)
    (checked_append 7840 5 2 partners33804_7840 partners33804_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33805 : (List.range' 33805 2).all checkCoverage=true := indexed_coverage_range 33805 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33804 : (List.range' 33804 3).all checkCoverage=true :=
  (checked_append 33804 1 2 cornerCoverage33804 cornerBlock33805)
set_option maxRecDepth 20000 in
private theorem partners33807_7829 : (List.range' 7829 5).all (neighborCheck 33807)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33807_7834 : (List.range' 7834 5).all (neighborCheck 33807)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33807_7839 : (List.range' 7839 6).all (neighborCheck 33807)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33807_7845 : (List.range' 7845 2).all (neighborCheck 33807)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33807 : (List.range' 33807 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33807 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 10 8
    (checked_append 7829 5 5 partners33807_7829 partners33807_7834)
    (checked_append 7839 6 2 partners33807_7839 partners33807_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33808 : (List.range' 33808 1).all checkCoverage=true := indexed_coverage_range 33808 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33807 : (List.range' 33807 2).all checkCoverage=true :=
  (checked_append 33807 1 1 cornerCoverage33807 cornerBlock33808)
set_option maxRecDepth 20000 in
private theorem cornerBlock33809 : (List.range' 33809 1).all checkCoverage=true := indexed_coverage_range 33809 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33810_7829 : (List.range' 7829 5).all (neighborCheck 33810)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33810_7834 : (List.range' 7834 5).all (neighborCheck 33810)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33810_7839 : (List.range' 7839 6).all (neighborCheck 33810)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33810_7845 : (List.range' 7845 2).all (neighborCheck 33810)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33810 : (List.range' 33810 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33810 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 10 8
    (checked_append 7829 5 5 partners33810_7829 partners33810_7834)
    (checked_append 7839 6 2 partners33810_7839 partners33810_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33811 : (List.range' 33811 1).all checkCoverage=true := indexed_coverage_range 33811 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33809 : (List.range' 33809 3).all checkCoverage=true :=
  (checked_append 33809 1 2
    cornerBlock33809
    (checked_append 33810 1 1 cornerCoverage33810 cornerBlock33811))
set_option maxRecDepth 20000 in
private theorem cornerBlock33812 : (List.range' 33812 1).all checkCoverage=true := indexed_coverage_range 33812 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33813_7829 : (List.range' 7829 5).all (neighborCheck 33813)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33813_7834 : (List.range' 7834 5).all (neighborCheck 33813)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33813_7839 : (List.range' 7839 6).all (neighborCheck 33813)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33813_7845 : (List.range' 7845 2).all (neighborCheck 33813)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33813 : (List.range' 33813 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33813 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 10 8
    (checked_append 7829 5 5 partners33813_7829 partners33813_7834)
    (checked_append 7839 6 2 partners33813_7839 partners33813_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33814 : (List.range' 33814 1).all checkCoverage=true := indexed_coverage_range 33814 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33812 : (List.range' 33812 3).all checkCoverage=true :=
  (checked_append 33812 1 2
    cornerBlock33812
    (checked_append 33813 1 1 cornerCoverage33813 cornerBlock33814))
set_option maxRecDepth 20000 in
private theorem cornerBlock33815 : (List.range' 33815 1).all checkCoverage=true := indexed_coverage_range 33815 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33816_7829 : (List.range' 7829 5).all (neighborCheck 33816)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33816_7834 : (List.range' 7834 5).all (neighborCheck 33816)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33816_7839 : (List.range' 7839 6).all (neighborCheck 33816)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33816_7845 : (List.range' 7845 2).all (neighborCheck 33816)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33816 : (List.range' 33816 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33816 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 10 8
    (checked_append 7829 5 5 partners33816_7829 partners33816_7834)
    (checked_append 7839 6 2 partners33816_7839 partners33816_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33817 : (List.range' 33817 2).all checkCoverage=true := indexed_coverage_range 33817 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33815 : (List.range' 33815 4).all checkCoverage=true :=
  (checked_append 33815 1 3
    cornerBlock33815
    (checked_append 33816 1 2 cornerCoverage33816 cornerBlock33817))
set_option maxRecDepth 20000 in
private theorem partners33819_7829 : (List.range' 7829 5).all (neighborCheck 33819)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33819_7834 : (List.range' 7834 5).all (neighborCheck 33819)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33819_7839 : (List.range' 7839 6).all (neighborCheck 33819)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33819_7845 : (List.range' 7845 2).all (neighborCheck 33819)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33819 : (List.range' 33819 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33819 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 10 8
    (checked_append 7829 5 5 partners33819_7829 partners33819_7834)
    (checked_append 7839 6 2 partners33819_7839 partners33819_7845)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33820 : (List.range' 33820 2).all checkCoverage=true := indexed_coverage_range 33820 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33819 : (List.range' 33819 3).all checkCoverage=true :=
  (checked_append 33819 1 2 cornerCoverage33819 cornerBlock33820)
set_option maxRecDepth 20000 in
private theorem partners33822_7829 : (List.range' 7829 5).all (neighborCheck 33822)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33822_7834 : (List.range' 7834 5).all (neighborCheck 33822)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33822_7839 : (List.range' 7839 5).all (neighborCheck 33822)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33822_7844 : (List.range' 7844 3).all (neighborCheck 33822)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33822 : (List.range' 33822 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33822 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 10 8
    (checked_append 7829 5 5 partners33822_7829 partners33822_7834)
    (checked_append 7839 5 3 partners33822_7839 partners33822_7844)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33823 : (List.range' 33823 2).all checkCoverage=true := indexed_coverage_range 33823 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33822 : (List.range' 33822 3).all checkCoverage=true :=
  (checked_append 33822 1 2 cornerCoverage33822 cornerBlock33823)
set_option maxRecDepth 20000 in
private theorem partners33825_7829 : (List.range' 7829 5).all (neighborCheck 33825)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33825_7834 : (List.range' 7834 5).all (neighborCheck 33825)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33825_7839 : (List.range' 7839 5).all (neighborCheck 33825)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33825_7844 : (List.range' 7844 3).all (neighborCheck 33825)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33825 : (List.range' 33825 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33825 7829 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7829 10 8
    (checked_append 7829 5 5 partners33825_7829 partners33825_7834)
    (checked_append 7839 5 3 partners33825_7839 partners33825_7844)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33826 : (List.range' 33826 2).all checkCoverage=true := indexed_coverage_range 33826 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33825 : (List.range' 33825 3).all checkCoverage=true :=
  (checked_append 33825 1 2 cornerCoverage33825 cornerBlock33826)
set_option maxRecDepth 20000 in
theorem coverRun33828 : (List.range' 33828 4).all checkCoverage=true := indexed_coverage_range 33828 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33832 : (List.range' 33832 5).all checkCoverage=true := indexed_coverage_range 33832 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33837 : (List.range' 33837 1).all checkCoverage=true := indexed_coverage_range 33837 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_20 (a : Nat) (lo : 33795≤a) (hi : a<33838) : checkCoverage a=true := by
  by_cases s33815 : a<33815
  ·
    by_cases s33804 : a<33804
    ·
      by_cases s33798 : a<33798
      ·
        exact List.all_eq_true.mp coverRun33795 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33801 : a<33801
        ·
          exact List.all_eq_true.mp coverRun33798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33801 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33809 : a<33809
      ·
        by_cases s33807 : a<33807
        ·
          exact List.all_eq_true.mp coverRun33804 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33807 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33812 : a<33812
        ·
          exact List.all_eq_true.mp coverRun33809 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33825 : a<33825
    ·
      by_cases s33819 : a<33819
      ·
        exact List.all_eq_true.mp coverRun33815 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33822 : a<33822
        ·
          exact List.all_eq_true.mp coverRun33819 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33832 : a<33832
      ·
        by_cases s33828 : a<33828
        ·
          exact List.all_eq_true.mp coverRun33825 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33828 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33837 : a<33837
        ·
          exact List.all_eq_true.mp coverRun33832 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33837 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
