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
theorem coverRun25764 : (List.range' 25764 16).all checkCoverage=true := indexed_coverage_range 25764 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25780 : (List.range' 25780 2).all checkCoverage=true := indexed_coverage_range 25780 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25782_12649 : (List.range' 12649 7).all (neighborCheck 25782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25782_12656 : (List.range' 12656 10).all (neighborCheck 25782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25782_12666 : (List.range' 12666 10).all (neighborCheck 25782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25782_12676 : (List.range' 12676 10).all (neighborCheck 25782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25782_12686 : (List.range' 12686 10).all (neighborCheck 25782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25782_12696 : (List.range' 12696 10).all (neighborCheck 25782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25782_12706 : (List.range' 12706 8).all (neighborCheck 25782)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25782 : (List.range' 25782 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25782 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25782_12649
      (checked_append 12656 10 10 partners25782_12656 partners25782_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25782_12676 partners25782_12686)
      (checked_append 12696 10 8 partners25782_12696 partners25782_12706))))

theorem coverRun25782 : (List.range' 25782 1).all checkCoverage=true :=
  cornerCoverage25782
set_option maxRecDepth 20000 in
theorem coverRun25783 : (List.range' 25783 2).all checkCoverage=true := indexed_coverage_range 25783 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25785_12649 : (List.range' 12649 7).all (neighborCheck 25785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25785_12656 : (List.range' 12656 10).all (neighborCheck 25785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25785_12666 : (List.range' 12666 10).all (neighborCheck 25785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25785_12676 : (List.range' 12676 10).all (neighborCheck 25785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25785_12686 : (List.range' 12686 10).all (neighborCheck 25785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25785_12696 : (List.range' 12696 10).all (neighborCheck 25785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25785_12706 : (List.range' 12706 8).all (neighborCheck 25785)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25785 : (List.range' 25785 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25785 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25785_12649
      (checked_append 12656 10 10 partners25785_12656 partners25785_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25785_12676 partners25785_12686)
      (checked_append 12696 10 8 partners25785_12696 partners25785_12706))))

theorem coverRun25785 : (List.range' 25785 1).all checkCoverage=true :=
  cornerCoverage25785
set_option maxRecDepth 20000 in
theorem coverRun25786 : (List.range' 25786 2).all checkCoverage=true := indexed_coverage_range 25786 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25788_12649 : (List.range' 12649 7).all (neighborCheck 25788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25788_12656 : (List.range' 12656 10).all (neighborCheck 25788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25788_12666 : (List.range' 12666 10).all (neighborCheck 25788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25788_12676 : (List.range' 12676 10).all (neighborCheck 25788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25788_12686 : (List.range' 12686 10).all (neighborCheck 25788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25788_12696 : (List.range' 12696 10).all (neighborCheck 25788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25788_12706 : (List.range' 12706 8).all (neighborCheck 25788)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25788 : (List.range' 25788 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25788 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25788_12649
      (checked_append 12656 10 10 partners25788_12656 partners25788_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25788_12676 partners25788_12686)
      (checked_append 12696 10 8 partners25788_12696 partners25788_12706))))

theorem coverRun25788 : (List.range' 25788 1).all checkCoverage=true :=
  cornerCoverage25788
set_option maxRecDepth 20000 in
theorem coverRun25789 : (List.range' 25789 2).all checkCoverage=true := indexed_coverage_range 25789 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25791_12649 : (List.range' 12649 7).all (neighborCheck 25791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25791_12656 : (List.range' 12656 10).all (neighborCheck 25791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25791_12666 : (List.range' 12666 10).all (neighborCheck 25791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25791_12676 : (List.range' 12676 10).all (neighborCheck 25791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25791_12686 : (List.range' 12686 10).all (neighborCheck 25791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25791_12696 : (List.range' 12696 10).all (neighborCheck 25791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25791_12706 : (List.range' 12706 8).all (neighborCheck 25791)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25791 : (List.range' 25791 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25791 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25791_12649
      (checked_append 12656 10 10 partners25791_12656 partners25791_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25791_12676 partners25791_12686)
      (checked_append 12696 10 8 partners25791_12696 partners25791_12706))))

theorem coverRun25791 : (List.range' 25791 1).all checkCoverage=true :=
  cornerCoverage25791
set_option maxRecDepth 20000 in
theorem coverRun25792 : (List.range' 25792 2).all checkCoverage=true := indexed_coverage_range 25792 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25794_12649 : (List.range' 12649 7).all (neighborCheck 25794)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25794_12656 : (List.range' 12656 10).all (neighborCheck 25794)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25794_12666 : (List.range' 12666 10).all (neighborCheck 25794)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25794_12676 : (List.range' 12676 10).all (neighborCheck 25794)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25794_12686 : (List.range' 12686 10).all (neighborCheck 25794)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25794_12696 : (List.range' 12696 10).all (neighborCheck 25794)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25794_12706 : (List.range' 12706 8).all (neighborCheck 25794)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25794 : (List.range' 25794 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25794 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25794_12649
      (checked_append 12656 10 10 partners25794_12656 partners25794_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25794_12676 partners25794_12686)
      (checked_append 12696 10 8 partners25794_12696 partners25794_12706))))

theorem coverRun25794 : (List.range' 25794 1).all checkCoverage=true :=
  cornerCoverage25794
set_option maxRecDepth 20000 in
theorem coverRun25795 : (List.range' 25795 2).all checkCoverage=true := indexed_coverage_range 25795 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25797_12649 : (List.range' 12649 7).all (neighborCheck 25797)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25797_12656 : (List.range' 12656 10).all (neighborCheck 25797)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25797_12666 : (List.range' 12666 10).all (neighborCheck 25797)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25797_12676 : (List.range' 12676 10).all (neighborCheck 25797)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25797_12686 : (List.range' 12686 10).all (neighborCheck 25797)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25797_12696 : (List.range' 12696 10).all (neighborCheck 25797)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25797_12706 : (List.range' 12706 8).all (neighborCheck 25797)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25797 : (List.range' 25797 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25797 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25797_12649
      (checked_append 12656 10 10 partners25797_12656 partners25797_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25797_12676 partners25797_12686)
      (checked_append 12696 10 8 partners25797_12696 partners25797_12706))))

theorem coverRun25797 : (List.range' 25797 1).all checkCoverage=true :=
  cornerCoverage25797
set_option maxRecDepth 20000 in
theorem coverRun25798 : (List.range' 25798 2).all checkCoverage=true := indexed_coverage_range 25798 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25800_12649 : (List.range' 12649 7).all (neighborCheck 25800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25800_12656 : (List.range' 12656 10).all (neighborCheck 25800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25800_12666 : (List.range' 12666 10).all (neighborCheck 25800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25800_12676 : (List.range' 12676 10).all (neighborCheck 25800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25800_12686 : (List.range' 12686 10).all (neighborCheck 25800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25800_12696 : (List.range' 12696 10).all (neighborCheck 25800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25800_12706 : (List.range' 12706 8).all (neighborCheck 25800)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25800 : (List.range' 25800 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25800 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25800_12649
      (checked_append 12656 10 10 partners25800_12656 partners25800_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25800_12676 partners25800_12686)
      (checked_append 12696 10 8 partners25800_12696 partners25800_12706))))

theorem coverRun25800 : (List.range' 25800 1).all checkCoverage=true :=
  cornerCoverage25800
set_option maxRecDepth 20000 in
theorem coverRun25801 : (List.range' 25801 2).all checkCoverage=true := indexed_coverage_range 25801 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25803_12649 : (List.range' 12649 7).all (neighborCheck 25803)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25803_12656 : (List.range' 12656 10).all (neighborCheck 25803)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25803_12666 : (List.range' 12666 10).all (neighborCheck 25803)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25803_12676 : (List.range' 12676 10).all (neighborCheck 25803)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25803_12686 : (List.range' 12686 10).all (neighborCheck 25803)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25803_12696 : (List.range' 12696 10).all (neighborCheck 25803)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25803_12706 : (List.range' 12706 8).all (neighborCheck 25803)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25803 : (List.range' 25803 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25803 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25803_12649
      (checked_append 12656 10 10 partners25803_12656 partners25803_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25803_12676 partners25803_12686)
      (checked_append 12696 10 8 partners25803_12696 partners25803_12706))))

theorem coverRun25803 : (List.range' 25803 1).all checkCoverage=true :=
  cornerCoverage25803
set_option maxRecDepth 20000 in
theorem coverRun25804 : (List.range' 25804 2).all checkCoverage=true := indexed_coverage_range 25804 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners25806_12649 : (List.range' 12649 7).all (neighborCheck 25806)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25806_12656 : (List.range' 12656 10).all (neighborCheck 25806)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25806_12666 : (List.range' 12666 10).all (neighborCheck 25806)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25806_12676 : (List.range' 12676 10).all (neighborCheck 25806)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25806_12686 : (List.range' 12686 10).all (neighborCheck 25806)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25806_12696 : (List.range' 12696 10).all (neighborCheck 25806)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners25806_12706 : (List.range' 12706 8).all (neighborCheck 25806)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage25806 : (List.range' 25806 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 25806 12649 65 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12649 27 38
    (checked_append 12649 7 20
      partners25806_12649
      (checked_append 12656 10 10 partners25806_12656 partners25806_12666))
    (checked_append 12676 20 18
      (checked_append 12676 10 10 partners25806_12676 partners25806_12686)
      (checked_append 12696 10 8 partners25806_12696 partners25806_12706))))

theorem coverRun25806 : (List.range' 25806 1).all checkCoverage=true :=
  cornerCoverage25806
set_option maxRecDepth 20000 in
theorem coverRun25807 : (List.range' 25807 2).all checkCoverage=true := indexed_coverage_range 25807 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar47_4 (a : Nat) (lo : 25764≤a) (hi : a<25809) : checkCoverage a=true := by
  by_cases s25794 : a<25794
  ·
    by_cases s25786 : a<25786
    ·
      by_cases s25782 : a<25782
      ·
        by_cases s25780 : a<25780
        ·
          exact List.all_eq_true.mp coverRun25764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25783 : a<25783
        ·
          exact List.all_eq_true.mp coverRun25782 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25785 : a<25785
          ·
            exact List.all_eq_true.mp coverRun25783 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25785 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25789 : a<25789
      ·
        by_cases s25788 : a<25788
        ·
          exact List.all_eq_true.mp coverRun25786 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25791 : a<25791
        ·
          exact List.all_eq_true.mp coverRun25789 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25792 : a<25792
          ·
            exact List.all_eq_true.mp coverRun25791 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25792 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25801 : a<25801
    ·
      by_cases s25797 : a<25797
      ·
        by_cases s25795 : a<25795
        ·
          exact List.all_eq_true.mp coverRun25794 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25795 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25798 : a<25798
        ·
          exact List.all_eq_true.mp coverRun25797 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25800 : a<25800
          ·
            exact List.all_eq_true.mp coverRun25798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25804 : a<25804
      ·
        by_cases s25803 : a<25803
        ·
          exact List.all_eq_true.mp coverRun25801 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25803 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25806 : a<25806
        ·
          exact List.all_eq_true.mp coverRun25804 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s25807 : a<25807
          ·
            exact List.all_eq_true.mp coverRun25806 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun25807 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
