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
private theorem partners32892_14052 : (List.range' 14052 5).all (neighborCheck 32892)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32892_14057 : (List.range' 14057 6).all (neighborCheck 32892)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32892_14063 : (List.range' 14063 5).all (neighborCheck 32892)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32892 : (List.range' 32892 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32892 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 5 11
    partners32892_14052
    (checked_append 14057 6 5 partners32892_14057 partners32892_14063)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32893 : (List.range' 32893 1).all checkCoverage=true := indexed_coverage_range 32893 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32892 : (List.range' 32892 2).all checkCoverage=true :=
  (checked_append 32892 1 1 cornerCoverage32892 cornerBlock32893)
set_option maxRecDepth 20000 in
private theorem partners32894_14097 : (List.range' 14097 6).all (neighborCheck 32894)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32894_14103 : (List.range' 14103 5).all (neighborCheck 32894)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32894_14108 : (List.range' 14108 2).all (neighborCheck 32894)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32894 : (List.range' 32894 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32894 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 6 7
    partners32894_14097
    (checked_append 14103 5 2 partners32894_14103 partners32894_14108)))

set_option maxRecDepth 20000 in
private theorem partners32895_14052 : (List.range' 14052 5).all (neighborCheck 32895)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32895_14057 : (List.range' 14057 6).all (neighborCheck 32895)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32895_14063 : (List.range' 14063 5).all (neighborCheck 32895)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32895 : (List.range' 32895 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32895 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 5 11
    partners32895_14052
    (checked_append 14057 6 5 partners32895_14057 partners32895_14063)))

theorem coverRun32894 : (List.range' 32894 2).all checkCoverage=true :=
  (checked_append 32894 1 1 cornerCoverage32894 cornerCoverage32895)
set_option maxRecDepth 20000 in
private theorem cornerBlock32896 : (List.range' 32896 2).all checkCoverage=true := indexed_coverage_range 32896 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32898_14052 : (List.range' 14052 5).all (neighborCheck 32898)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32898_14057 : (List.range' 14057 6).all (neighborCheck 32898)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32898_14063 : (List.range' 14063 5).all (neighborCheck 32898)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32898 : (List.range' 32898 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32898 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 5 11
    partners32898_14052
    (checked_append 14057 6 5 partners32898_14057 partners32898_14063)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32899 : (List.range' 32899 1).all checkCoverage=true := indexed_coverage_range 32899 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32896 : (List.range' 32896 4).all checkCoverage=true :=
  (checked_append 32896 2 2
    cornerBlock32896
    (checked_append 32898 1 1 cornerCoverage32898 cornerBlock32899))
set_option maxRecDepth 20000 in
private theorem cornerBlock32900 : (List.range' 32900 1).all checkCoverage=true := indexed_coverage_range 32900 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32901_14052 : (List.range' 14052 5).all (neighborCheck 32901)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32901_14057 : (List.range' 14057 6).all (neighborCheck 32901)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32901_14063 : (List.range' 14063 5).all (neighborCheck 32901)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32901 : (List.range' 32901 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32901 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 5 11
    partners32901_14052
    (checked_append 14057 6 5 partners32901_14057 partners32901_14063)))

theorem coverRun32900 : (List.range' 32900 2).all checkCoverage=true :=
  (checked_append 32900 1 1 cornerBlock32900 cornerCoverage32901)
set_option maxRecDepth 20000 in
private theorem partners32902_14097 : (List.range' 14097 6).all (neighborCheck 32902)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32902_14103 : (List.range' 14103 5).all (neighborCheck 32902)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32902_14108 : (List.range' 14108 2).all (neighborCheck 32902)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32902 : (List.range' 32902 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32902 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 6 7
    partners32902_14097
    (checked_append 14103 5 2 partners32902_14103 partners32902_14108)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32903 : (List.range' 32903 1).all checkCoverage=true := indexed_coverage_range 32903 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32902 : (List.range' 32902 2).all checkCoverage=true :=
  (checked_append 32902 1 1 cornerCoverage32902 cornerBlock32903)
set_option maxRecDepth 20000 in
private theorem partners32904_14052 : (List.range' 14052 5).all (neighborCheck 32904)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32904_14057 : (List.range' 14057 5).all (neighborCheck 32904)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32904_14062 : (List.range' 14062 6).all (neighborCheck 32904)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32904 : (List.range' 32904 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32904 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 5 11
    partners32904_14052
    (checked_append 14057 5 6 partners32904_14057 partners32904_14062)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32905 : (List.range' 32905 2).all checkCoverage=true := indexed_coverage_range 32905 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32904 : (List.range' 32904 3).all checkCoverage=true :=
  (checked_append 32904 1 2 cornerCoverage32904 cornerBlock32905)
set_option maxRecDepth 20000 in
private theorem partners32907_14052 : (List.range' 14052 5).all (neighborCheck 32907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32907_14057 : (List.range' 14057 5).all (neighborCheck 32907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32907_14062 : (List.range' 14062 6).all (neighborCheck 32907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32907 : (List.range' 32907 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32907 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 5 11
    partners32907_14052
    (checked_append 14057 5 6 partners32907_14057 partners32907_14062)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32908 : (List.range' 32908 2).all checkCoverage=true := indexed_coverage_range 32908 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32907 : (List.range' 32907 3).all checkCoverage=true :=
  (checked_append 32907 1 2 cornerCoverage32907 cornerBlock32908)
set_option maxRecDepth 20000 in
private theorem partners32910_14052 : (List.range' 14052 5).all (neighborCheck 32910)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32910_14057 : (List.range' 14057 5).all (neighborCheck 32910)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32910_14062 : (List.range' 14062 6).all (neighborCheck 32910)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32910 : (List.range' 32910 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32910 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 5 11
    partners32910_14052
    (checked_append 14057 5 6 partners32910_14057 partners32910_14062)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32911 : (List.range' 32911 2).all checkCoverage=true := indexed_coverage_range 32911 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32910 : (List.range' 32910 3).all checkCoverage=true :=
  (checked_append 32910 1 2 cornerCoverage32910 cornerBlock32911)
set_option maxRecDepth 20000 in
private theorem partners32913_14052 : (List.range' 14052 5).all (neighborCheck 32913)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32913_14057 : (List.range' 14057 5).all (neighborCheck 32913)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32913_14062 : (List.range' 14062 6).all (neighborCheck 32913)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32913 : (List.range' 32913 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32913 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 5 11
    partners32913_14052
    (checked_append 14057 5 6 partners32913_14057 partners32913_14062)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32914 : (List.range' 32914 2).all checkCoverage=true := indexed_coverage_range 32914 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32913 : (List.range' 32913 3).all checkCoverage=true :=
  (checked_append 32913 1 2 cornerCoverage32913 cornerBlock32914)
set_option maxRecDepth 20000 in
private theorem partners32916_14052 : (List.range' 14052 5).all (neighborCheck 32916)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32916_14057 : (List.range' 14057 5).all (neighborCheck 32916)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32916_14062 : (List.range' 14062 6).all (neighborCheck 32916)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32916 : (List.range' 32916 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32916 14052 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14052 5 11
    partners32916_14052
    (checked_append 14057 5 6 partners32916_14057 partners32916_14062)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32917 : (List.range' 32917 2).all checkCoverage=true := indexed_coverage_range 32917 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32916 : (List.range' 32916 3).all checkCoverage=true :=
  (checked_append 32916 1 2 cornerCoverage32916 cornerBlock32917)
set_option maxRecDepth 20000 in
private theorem partners32919_14240 : (List.range' 14240 6).all (neighborCheck 32919)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32919_14246 : (List.range' 14246 5).all (neighborCheck 32919)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32919_14251 : (List.range' 14251 1).all (neighborCheck 32919)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32919 : (List.range' 32919 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32919 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 6 6
    partners32919_14240
    (checked_append 14246 5 1 partners32919_14246 partners32919_14251)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32920 : (List.range' 32920 2).all checkCoverage=true := indexed_coverage_range 32920 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32919 : (List.range' 32919 3).all checkCoverage=true :=
  (checked_append 32919 1 2 cornerCoverage32919 cornerBlock32920)
set_option maxRecDepth 20000 in
private theorem partners32922_14240 : (List.range' 14240 5).all (neighborCheck 32922)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32922_14245 : (List.range' 14245 6).all (neighborCheck 32922)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32922_14251 : (List.range' 14251 1).all (neighborCheck 32922)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32922 : (List.range' 32922 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32922 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 5 7
    partners32922_14240
    (checked_append 14245 6 1 partners32922_14245 partners32922_14251)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32923 : (List.range' 32923 2).all checkCoverage=true := indexed_coverage_range 32923 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32922 : (List.range' 32922 3).all checkCoverage=true :=
  (checked_append 32922 1 2 cornerCoverage32922 cornerBlock32923)
set_option maxRecDepth 20000 in
private theorem partners32925_14240 : (List.range' 14240 5).all (neighborCheck 32925)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32925_14245 : (List.range' 14245 6).all (neighborCheck 32925)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32925_14251 : (List.range' 14251 1).all (neighborCheck 32925)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32925 : (List.range' 32925 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32925 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 5 7
    partners32925_14240
    (checked_append 14245 6 1 partners32925_14245 partners32925_14251)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32926 : (List.range' 32926 2).all checkCoverage=true := indexed_coverage_range 32926 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun32925 : (List.range' 32925 3).all checkCoverage=true :=
  (checked_append 32925 1 2 cornerCoverage32925 cornerBlock32926)
set_option maxRecDepth 20000 in
private theorem partners32928_14240 : (List.range' 14240 5).all (neighborCheck 32928)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32928_14245 : (List.range' 14245 6).all (neighborCheck 32928)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32928_14251 : (List.range' 14251 1).all (neighborCheck 32928)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32928 : (List.range' 32928 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32928 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 5 7
    partners32928_14240
    (checked_append 14245 6 1 partners32928_14245 partners32928_14251)))

set_option maxRecDepth 20000 in
private theorem cornerBlock32929 : (List.range' 32929 2).all checkCoverage=true := indexed_coverage_range 32929 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32931_14240 : (List.range' 14240 5).all (neighborCheck 32931)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32931_14245 : (List.range' 14245 6).all (neighborCheck 32931)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32931_14251 : (List.range' 14251 1).all (neighborCheck 32931)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32931 : (List.range' 32931 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32931 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 5 7
    partners32931_14240
    (checked_append 14245 6 1 partners32931_14245 partners32931_14251)))

theorem coverRun32928 : (List.range' 32928 4).all checkCoverage=true :=
  (checked_append 32928 1 3
    cornerCoverage32928
    (checked_append 32929 2 1 cornerBlock32929 cornerCoverage32931))
set_option maxRecDepth 20000 in
private theorem cornerBlock32932 : (List.range' 32932 2).all checkCoverage=true := indexed_coverage_range 32932 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32934_14240 : (List.range' 14240 5).all (neighborCheck 32934)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32934_14245 : (List.range' 14245 6).all (neighborCheck 32934)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32934_14251 : (List.range' 14251 1).all (neighborCheck 32934)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32934 : (List.range' 32934 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32934 14240 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14240 5 7
    partners32934_14240
    (checked_append 14245 6 1 partners32934_14245 partners32934_14251)))

theorem coverRun32932 : (List.range' 32932 3).all checkCoverage=true :=
  (checked_append 32932 2 1 cornerBlock32932 cornerCoverage32934)
theorem coverageStar60_32 (a : Nat) (lo : 32892≤a) (hi : a<32935) : checkCoverage a=true := by
  by_cases s32910 : a<32910
  ·
    by_cases s32900 : a<32900
    ·
      by_cases s32894 : a<32894
      ·
        exact List.all_eq_true.mp coverRun32892 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32896 : a<32896
        ·
          exact List.all_eq_true.mp coverRun32894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32896 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32904 : a<32904
      ·
        by_cases s32902 : a<32902
        ·
          exact List.all_eq_true.mp coverRun32900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32902 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32907 : a<32907
        ·
          exact List.all_eq_true.mp coverRun32904 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32907 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32922 : a<32922
    ·
      by_cases s32916 : a<32916
      ·
        by_cases s32913 : a<32913
        ·
          exact List.all_eq_true.mp coverRun32910 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32913 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32919 : a<32919
        ·
          exact List.all_eq_true.mp coverRun32916 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32919 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32928 : a<32928
      ·
        by_cases s32925 : a<32925
        ·
          exact List.all_eq_true.mp coverRun32922 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32925 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32932 : a<32932
        ·
          exact List.all_eq_true.mp coverRun32928 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
