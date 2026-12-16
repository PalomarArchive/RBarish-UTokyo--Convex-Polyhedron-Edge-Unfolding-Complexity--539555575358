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
private theorem partners33912_7509 : (List.range' 7509 5).all (neighborCheck 33912)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33912_7514 : (List.range' 7514 5).all (neighborCheck 33912)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33912_7519 : (List.range' 7519 3).all (neighborCheck 33912)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33912 : (List.range' 33912 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33912 7509 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7509 5 8
    partners33912_7509
    (checked_append 7514 5 3 partners33912_7514 partners33912_7519)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33913 : (List.range' 33913 4).all checkCoverage=true := indexed_coverage_range 33913 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33912 : (List.range' 33912 5).all checkCoverage=true :=
  (checked_append 33912 1 4 cornerCoverage33912 cornerBlock33913)
set_option maxRecDepth 20000 in
theorem coverRun33917 : (List.range' 33917 6).all checkCoverage=true := indexed_coverage_range 33917 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33923 : (List.range' 33923 4).all checkCoverage=true := indexed_coverage_range 33923 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33927_7250 : (List.range' 7250 6).all (neighborCheck 33927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33927_7256 : (List.range' 7256 5).all (neighborCheck 33927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33927_7261 : (List.range' 7261 5).all (neighborCheck 33927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33927_7266 : (List.range' 7266 2).all (neighborCheck 33927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33927 : (List.range' 33927 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33927 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 6 5 partners33927_7250 partners33927_7256)
    (checked_append 7261 5 2 partners33927_7261 partners33927_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33928 : (List.range' 33928 1).all checkCoverage=true := indexed_coverage_range 33928 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33927 : (List.range' 33927 2).all checkCoverage=true :=
  (checked_append 33927 1 1 cornerCoverage33927 cornerBlock33928)
set_option maxRecDepth 20000 in
private theorem cornerBlock33929 : (List.range' 33929 1).all checkCoverage=true := indexed_coverage_range 33929 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33930_7250 : (List.range' 7250 6).all (neighborCheck 33930)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33930_7256 : (List.range' 7256 5).all (neighborCheck 33930)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33930_7261 : (List.range' 7261 5).all (neighborCheck 33930)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33930_7266 : (List.range' 7266 2).all (neighborCheck 33930)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33930 : (List.range' 33930 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33930 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 6 5 partners33930_7250 partners33930_7256)
    (checked_append 7261 5 2 partners33930_7261 partners33930_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33931 : (List.range' 33931 1).all checkCoverage=true := indexed_coverage_range 33931 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33929 : (List.range' 33929 3).all checkCoverage=true :=
  (checked_append 33929 1 2
    cornerBlock33929
    (checked_append 33930 1 1 cornerCoverage33930 cornerBlock33931))
set_option maxRecDepth 20000 in
private theorem cornerBlock33932 : (List.range' 33932 1).all checkCoverage=true := indexed_coverage_range 33932 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33933_7250 : (List.range' 7250 5).all (neighborCheck 33933)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33933_7255 : (List.range' 7255 6).all (neighborCheck 33933)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33933_7261 : (List.range' 7261 5).all (neighborCheck 33933)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33933_7266 : (List.range' 7266 2).all (neighborCheck 33933)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33933 : (List.range' 33933 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33933 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 5 6 partners33933_7250 partners33933_7255)
    (checked_append 7261 5 2 partners33933_7261 partners33933_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33934 : (List.range' 33934 1).all checkCoverage=true := indexed_coverage_range 33934 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33932 : (List.range' 33932 3).all checkCoverage=true :=
  (checked_append 33932 1 2
    cornerBlock33932
    (checked_append 33933 1 1 cornerCoverage33933 cornerBlock33934))
set_option maxRecDepth 20000 in
private theorem cornerBlock33935 : (List.range' 33935 1).all checkCoverage=true := indexed_coverage_range 33935 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33936_7250 : (List.range' 7250 5).all (neighborCheck 33936)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33936_7255 : (List.range' 7255 6).all (neighborCheck 33936)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33936_7261 : (List.range' 7261 5).all (neighborCheck 33936)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33936_7266 : (List.range' 7266 2).all (neighborCheck 33936)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33936 : (List.range' 33936 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33936 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 5 6 partners33936_7250 partners33936_7255)
    (checked_append 7261 5 2 partners33936_7261 partners33936_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33937 : (List.range' 33937 2).all checkCoverage=true := indexed_coverage_range 33937 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33935 : (List.range' 33935 4).all checkCoverage=true :=
  (checked_append 33935 1 3
    cornerBlock33935
    (checked_append 33936 1 2 cornerCoverage33936 cornerBlock33937))
set_option maxRecDepth 20000 in
private theorem partners33939_7250 : (List.range' 7250 5).all (neighborCheck 33939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33939_7255 : (List.range' 7255 6).all (neighborCheck 33939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33939_7261 : (List.range' 7261 5).all (neighborCheck 33939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33939_7266 : (List.range' 7266 2).all (neighborCheck 33939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33939 : (List.range' 33939 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33939 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 5 6 partners33939_7250 partners33939_7255)
    (checked_append 7261 5 2 partners33939_7261 partners33939_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33940 : (List.range' 33940 2).all checkCoverage=true := indexed_coverage_range 33940 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33939 : (List.range' 33939 3).all checkCoverage=true :=
  (checked_append 33939 1 2 cornerCoverage33939 cornerBlock33940)
set_option maxRecDepth 20000 in
private theorem partners33942_7250 : (List.range' 7250 5).all (neighborCheck 33942)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33942_7255 : (List.range' 7255 6).all (neighborCheck 33942)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33942_7261 : (List.range' 7261 5).all (neighborCheck 33942)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33942_7266 : (List.range' 7266 2).all (neighborCheck 33942)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33942 : (List.range' 33942 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33942 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 5 6 partners33942_7250 partners33942_7255)
    (checked_append 7261 5 2 partners33942_7261 partners33942_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33943 : (List.range' 33943 2).all checkCoverage=true := indexed_coverage_range 33943 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33942 : (List.range' 33942 3).all checkCoverage=true :=
  (checked_append 33942 1 2 cornerCoverage33942 cornerBlock33943)
set_option maxRecDepth 20000 in
private theorem partners33945_7250 : (List.range' 7250 5).all (neighborCheck 33945)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33945_7255 : (List.range' 7255 6).all (neighborCheck 33945)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33945_7261 : (List.range' 7261 5).all (neighborCheck 33945)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33945_7266 : (List.range' 7266 2).all (neighborCheck 33945)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33945 : (List.range' 33945 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33945 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 11 7
    (checked_append 7250 5 6 partners33945_7250 partners33945_7255)
    (checked_append 7261 5 2 partners33945_7261 partners33945_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33946 : (List.range' 33946 2).all checkCoverage=true := indexed_coverage_range 33946 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33945 : (List.range' 33945 3).all checkCoverage=true :=
  (checked_append 33945 1 2 cornerCoverage33945 cornerBlock33946)
set_option maxRecDepth 20000 in
private theorem partners33948_7250 : (List.range' 7250 5).all (neighborCheck 33948)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33948_7255 : (List.range' 7255 5).all (neighborCheck 33948)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33948_7260 : (List.range' 7260 6).all (neighborCheck 33948)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33948_7266 : (List.range' 7266 2).all (neighborCheck 33948)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33948 : (List.range' 33948 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33948 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 10 8
    (checked_append 7250 5 5 partners33948_7250 partners33948_7255)
    (checked_append 7260 6 2 partners33948_7260 partners33948_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33949 : (List.range' 33949 2).all checkCoverage=true := indexed_coverage_range 33949 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33948 : (List.range' 33948 3).all checkCoverage=true :=
  (checked_append 33948 1 2 cornerCoverage33948 cornerBlock33949)
set_option maxRecDepth 20000 in
private theorem partners33951_7250 : (List.range' 7250 5).all (neighborCheck 33951)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33951_7255 : (List.range' 7255 5).all (neighborCheck 33951)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33951_7260 : (List.range' 7260 6).all (neighborCheck 33951)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33951_7266 : (List.range' 7266 2).all (neighborCheck 33951)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33951 : (List.range' 33951 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33951 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 10 8
    (checked_append 7250 5 5 partners33951_7250 partners33951_7255)
    (checked_append 7260 6 2 partners33951_7260 partners33951_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33952 : (List.range' 33952 2).all checkCoverage=true := indexed_coverage_range 33952 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33951 : (List.range' 33951 3).all checkCoverage=true :=
  (checked_append 33951 1 2 cornerCoverage33951 cornerBlock33952)
set_option maxRecDepth 20000 in
private theorem partners33954_7250 : (List.range' 7250 5).all (neighborCheck 33954)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33954_7255 : (List.range' 7255 5).all (neighborCheck 33954)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33954_7260 : (List.range' 7260 6).all (neighborCheck 33954)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33954_7266 : (List.range' 7266 2).all (neighborCheck 33954)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33954 : (List.range' 33954 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33954 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 10 8
    (checked_append 7250 5 5 partners33954_7250 partners33954_7255)
    (checked_append 7260 6 2 partners33954_7260 partners33954_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33955 : (List.range' 33955 1).all checkCoverage=true := indexed_coverage_range 33955 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33954 : (List.range' 33954 2).all checkCoverage=true :=
  (checked_append 33954 1 1 cornerCoverage33954 cornerBlock33955)
set_option maxRecDepth 20000 in
theorem coverRun33956 : (List.range' 33956 1).all checkCoverage=true := indexed_coverage_range 33956 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_23 (a : Nat) (lo : 33912≤a) (hi : a<33957) : checkCoverage a=true := by
  by_cases s33939 : a<33939
  ·
    by_cases s33927 : a<33927
    ·
      by_cases s33917 : a<33917
      ·
        exact List.all_eq_true.mp coverRun33912 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33923 : a<33923
        ·
          exact List.all_eq_true.mp coverRun33917 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33923 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33932 : a<33932
      ·
        by_cases s33929 : a<33929
        ·
          exact List.all_eq_true.mp coverRun33927 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33929 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33935 : a<33935
        ·
          exact List.all_eq_true.mp coverRun33932 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33935 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33948 : a<33948
    ·
      by_cases s33942 : a<33942
      ·
        exact List.all_eq_true.mp coverRun33939 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33945 : a<33945
        ·
          exact List.all_eq_true.mp coverRun33942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33945 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33954 : a<33954
      ·
        by_cases s33951 : a<33951
        ·
          exact List.all_eq_true.mp coverRun33948 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33951 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33956 : a<33956
        ·
          exact List.all_eq_true.mp coverRun33954 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
