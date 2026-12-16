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
private theorem partners33870_6989 : (List.range' 6989 5).all (neighborCheck 33870)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33870_6994 : (List.range' 6994 5).all (neighborCheck 33870)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33870_6999 : (List.range' 6999 6).all (neighborCheck 33870)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33870_7005 : (List.range' 7005 5).all (neighborCheck 33870)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33870 : (List.range' 33870 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33870 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 10 11
    (checked_append 6989 5 5 partners33870_6989 partners33870_6994)
    (checked_append 6999 6 5 partners33870_6999 partners33870_7005)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33871 : (List.range' 33871 2).all checkCoverage=true := indexed_coverage_range 33871 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33870 : (List.range' 33870 3).all checkCoverage=true :=
  (checked_append 33870 1 2 cornerCoverage33870 cornerBlock33871)
set_option maxRecDepth 20000 in
private theorem partners33873_6989 : (List.range' 6989 5).all (neighborCheck 33873)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33873_6994 : (List.range' 6994 5).all (neighborCheck 33873)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33873_6999 : (List.range' 6999 5).all (neighborCheck 33873)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33873_7004 : (List.range' 7004 6).all (neighborCheck 33873)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33873 : (List.range' 33873 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33873 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 10 11
    (checked_append 6989 5 5 partners33873_6989 partners33873_6994)
    (checked_append 6999 5 6 partners33873_6999 partners33873_7004)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33874 : (List.range' 33874 2).all checkCoverage=true := indexed_coverage_range 33874 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33873 : (List.range' 33873 3).all checkCoverage=true :=
  (checked_append 33873 1 2 cornerCoverage33873 cornerBlock33874)
set_option maxRecDepth 20000 in
private theorem partners33876_6989 : (List.range' 6989 5).all (neighborCheck 33876)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33876_6994 : (List.range' 6994 5).all (neighborCheck 33876)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33876_6999 : (List.range' 6999 5).all (neighborCheck 33876)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33876_7004 : (List.range' 7004 6).all (neighborCheck 33876)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33876 : (List.range' 33876 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33876 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 10 11
    (checked_append 6989 5 5 partners33876_6989 partners33876_6994)
    (checked_append 6999 5 6 partners33876_6999 partners33876_7004)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33877 : (List.range' 33877 1).all checkCoverage=true := indexed_coverage_range 33877 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33876 : (List.range' 33876 2).all checkCoverage=true :=
  (checked_append 33876 1 1 cornerCoverage33876 cornerBlock33877)
set_option maxRecDepth 20000 in
private theorem cornerBlock33878 : (List.range' 33878 1).all checkCoverage=true := indexed_coverage_range 33878 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33879_6989 : (List.range' 6989 5).all (neighborCheck 33879)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33879_6994 : (List.range' 6994 5).all (neighborCheck 33879)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33879_6999 : (List.range' 6999 5).all (neighborCheck 33879)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33879_7004 : (List.range' 7004 6).all (neighborCheck 33879)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33879 : (List.range' 33879 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33879 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 10 11
    (checked_append 6989 5 5 partners33879_6989 partners33879_6994)
    (checked_append 6999 5 6 partners33879_6999 partners33879_7004)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33880 : (List.range' 33880 1).all checkCoverage=true := indexed_coverage_range 33880 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33878 : (List.range' 33878 3).all checkCoverage=true :=
  (checked_append 33878 1 2
    cornerBlock33878
    (checked_append 33879 1 1 cornerCoverage33879 cornerBlock33880))
set_option maxRecDepth 20000 in
private theorem cornerBlock33881 : (List.range' 33881 1).all checkCoverage=true := indexed_coverage_range 33881 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33882_6989 : (List.range' 6989 5).all (neighborCheck 33882)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33882_6994 : (List.range' 6994 5).all (neighborCheck 33882)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33882_6999 : (List.range' 6999 5).all (neighborCheck 33882)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33882_7004 : (List.range' 7004 6).all (neighborCheck 33882)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33882 : (List.range' 33882 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33882 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 10 11
    (checked_append 6989 5 5 partners33882_6989 partners33882_6994)
    (checked_append 6999 5 6 partners33882_6999 partners33882_7004)))

theorem coverRun33881 : (List.range' 33881 2).all checkCoverage=true :=
  (checked_append 33881 1 1 cornerBlock33881 cornerCoverage33882)
set_option maxRecDepth 20000 in
private theorem cornerBlock33883 : (List.range' 33883 2).all checkCoverage=true := indexed_coverage_range 33883 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33885_6989 : (List.range' 6989 5).all (neighborCheck 33885)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33885_6994 : (List.range' 6994 5).all (neighborCheck 33885)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33885_6999 : (List.range' 6999 5).all (neighborCheck 33885)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33885_7004 : (List.range' 7004 6).all (neighborCheck 33885)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33885 : (List.range' 33885 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33885 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 10 11
    (checked_append 6989 5 5 partners33885_6989 partners33885_6994)
    (checked_append 6999 5 6 partners33885_6999 partners33885_7004)))

theorem coverRun33883 : (List.range' 33883 3).all checkCoverage=true :=
  (checked_append 33883 2 1 cornerBlock33883 cornerCoverage33885)
set_option maxRecDepth 20000 in
private theorem cornerBlock33886 : (List.range' 33886 1).all checkCoverage=true := indexed_coverage_range 33886 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33887_7250 : (List.range' 7250 6).all (neighborCheck 33887)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33887_7256 : (List.range' 7256 5).all (neighborCheck 33887)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33887_7261 : (List.range' 7261 5).all (neighborCheck 33887)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33887_7266 : (List.range' 7266 2).all (neighborCheck 33887)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33887 : (List.range' 33887 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33887 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 6 5 partners33887_7250 partners33887_7256)
    (checked_append 7261 5 2 partners33887_7261 partners33887_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33888 : (List.range' 33888 1).all checkCoverage=true := indexed_coverage_range 33888 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33886 : (List.range' 33886 3).all checkCoverage=true :=
  (checked_append 33886 1 2
    cornerBlock33886
    (checked_append 33887 1 1 cornerCoverage33887 cornerBlock33888))
set_option maxRecDepth 20000 in
theorem coverRun33889 : (List.range' 33889 5).all checkCoverage=true := indexed_coverage_range 33889 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33894_7509 : (List.range' 7509 5).all (neighborCheck 33894)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33894_7514 : (List.range' 7514 6).all (neighborCheck 33894)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33894_7520 : (List.range' 7520 2).all (neighborCheck 33894)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33894 : (List.range' 33894 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33894 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 5 8
    partners33894_7509
    (checked_append 7514 6 2 partners33894_7514 partners33894_7520)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33895 : (List.range' 33895 2).all checkCoverage=true := indexed_coverage_range 33895 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33894 : (List.range' 33894 3).all checkCoverage=true :=
  (checked_append 33894 1 2 cornerCoverage33894 cornerBlock33895)
set_option maxRecDepth 20000 in
private theorem partners33897_7509 : (List.range' 7509 5).all (neighborCheck 33897)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33897_7514 : (List.range' 7514 6).all (neighborCheck 33897)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33897_7520 : (List.range' 7520 2).all (neighborCheck 33897)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33897 : (List.range' 33897 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33897 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 5 8
    partners33897_7509
    (checked_append 7514 6 2 partners33897_7514 partners33897_7520)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33898 : (List.range' 33898 2).all checkCoverage=true := indexed_coverage_range 33898 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33897 : (List.range' 33897 3).all checkCoverage=true :=
  (checked_append 33897 1 2 cornerCoverage33897 cornerBlock33898)
set_option maxRecDepth 20000 in
private theorem partners33900_7509 : (List.range' 7509 5).all (neighborCheck 33900)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33900_7514 : (List.range' 7514 6).all (neighborCheck 33900)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33900_7520 : (List.range' 7520 2).all (neighborCheck 33900)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33900 : (List.range' 33900 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33900 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 5 8
    partners33900_7509
    (checked_append 7514 6 2 partners33900_7514 partners33900_7520)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33901 : (List.range' 33901 2).all checkCoverage=true := indexed_coverage_range 33901 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33900 : (List.range' 33900 3).all checkCoverage=true :=
  (checked_append 33900 1 2 cornerCoverage33900 cornerBlock33901)
set_option maxRecDepth 20000 in
private theorem partners33903_7509 : (List.range' 7509 5).all (neighborCheck 33903)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33903_7514 : (List.range' 7514 6).all (neighborCheck 33903)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33903_7520 : (List.range' 7520 2).all (neighborCheck 33903)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33903 : (List.range' 33903 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33903 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 5 8
    partners33903_7509
    (checked_append 7514 6 2 partners33903_7514 partners33903_7520)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33904 : (List.range' 33904 2).all checkCoverage=true := indexed_coverage_range 33904 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33903 : (List.range' 33903 3).all checkCoverage=true :=
  (checked_append 33903 1 2 cornerCoverage33903 cornerBlock33904)
set_option maxRecDepth 20000 in
private theorem partners33906_7509 : (List.range' 7509 5).all (neighborCheck 33906)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33906_7514 : (List.range' 7514 6).all (neighborCheck 33906)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33906_7520 : (List.range' 7520 2).all (neighborCheck 33906)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33906 : (List.range' 33906 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33906 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 5 8
    partners33906_7509
    (checked_append 7514 6 2 partners33906_7514 partners33906_7520)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33907 : (List.range' 33907 2).all checkCoverage=true := indexed_coverage_range 33907 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33906 : (List.range' 33906 3).all checkCoverage=true :=
  (checked_append 33906 1 2 cornerCoverage33906 cornerBlock33907)
set_option maxRecDepth 20000 in
private theorem partners33909_7509 : (List.range' 7509 5).all (neighborCheck 33909)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33909_7514 : (List.range' 7514 5).all (neighborCheck 33909)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33909_7519 : (List.range' 7519 3).all (neighborCheck 33909)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33909 : (List.range' 33909 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33909 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 5 8
    partners33909_7509
    (checked_append 7514 5 3 partners33909_7514 partners33909_7519)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33910 : (List.range' 33910 2).all checkCoverage=true := indexed_coverage_range 33910 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33909 : (List.range' 33909 3).all checkCoverage=true :=
  (checked_append 33909 1 2 cornerCoverage33909 cornerBlock33910)
theorem coverageStar62_22 (a : Nat) (lo : 33870≤a) (hi : a<33912) : checkCoverage a=true := by
  by_cases s33889 : a<33889
  ·
    by_cases s33878 : a<33878
    ·
      by_cases s33873 : a<33873
      ·
        exact List.all_eq_true.mp coverRun33870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33876 : a<33876
        ·
          exact List.all_eq_true.mp coverRun33873 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33876 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33883 : a<33883
      ·
        by_cases s33881 : a<33881
        ·
          exact List.all_eq_true.mp coverRun33878 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33881 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33886 : a<33886
        ·
          exact List.all_eq_true.mp coverRun33883 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33886 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33900 : a<33900
    ·
      by_cases s33894 : a<33894
      ·
        exact List.all_eq_true.mp coverRun33889 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33897 : a<33897
        ·
          exact List.all_eq_true.mp coverRun33894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33897 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33906 : a<33906
      ·
        by_cases s33903 : a<33903
        ·
          exact List.all_eq_true.mp coverRun33900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33903 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33909 : a<33909
        ·
          exact List.all_eq_true.mp coverRun33906 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33909 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
