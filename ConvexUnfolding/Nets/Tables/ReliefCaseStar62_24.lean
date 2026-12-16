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
private theorem partners33957_7250 : (List.range' 7250 5).all (neighborCheck 33957)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33957_7255 : (List.range' 7255 5).all (neighborCheck 33957)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33957_7260 : (List.range' 7260 6).all (neighborCheck 33957)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33957_7266 : (List.range' 7266 2).all (neighborCheck 33957)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33957 : (List.range' 33957 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33957 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 10 8
    (checked_append 7250 5 5 partners33957_7250 partners33957_7255)
    (checked_append 7260 6 2 partners33957_7260 partners33957_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33958 : (List.range' 33958 2).all checkCoverage=true := indexed_coverage_range 33958 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33957 : (List.range' 33957 3).all checkCoverage=true :=
  (checked_append 33957 1 2 cornerCoverage33957 cornerBlock33958)
set_option maxRecDepth 20000 in
private theorem partners33960_7250 : (List.range' 7250 5).all (neighborCheck 33960)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33960_7255 : (List.range' 7255 5).all (neighborCheck 33960)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33960_7260 : (List.range' 7260 6).all (neighborCheck 33960)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33960_7266 : (List.range' 7266 2).all (neighborCheck 33960)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33960 : (List.range' 33960 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33960 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 10 8
    (checked_append 7250 5 5 partners33960_7250 partners33960_7255)
    (checked_append 7260 6 2 partners33960_7260 partners33960_7266)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33961 : (List.range' 33961 2).all checkCoverage=true := indexed_coverage_range 33961 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33960 : (List.range' 33960 3).all checkCoverage=true :=
  (checked_append 33960 1 2 cornerCoverage33960 cornerBlock33961)
set_option maxRecDepth 20000 in
private theorem partners33963_7250 : (List.range' 7250 5).all (neighborCheck 33963)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33963_7255 : (List.range' 7255 5).all (neighborCheck 33963)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33963_7260 : (List.range' 7260 5).all (neighborCheck 33963)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33963_7265 : (List.range' 7265 3).all (neighborCheck 33963)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33963 : (List.range' 33963 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33963 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 10 8
    (checked_append 7250 5 5 partners33963_7250 partners33963_7255)
    (checked_append 7260 5 3 partners33963_7260 partners33963_7265)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33964 : (List.range' 33964 2).all checkCoverage=true := indexed_coverage_range 33964 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33963 : (List.range' 33963 3).all checkCoverage=true :=
  (checked_append 33963 1 2 cornerCoverage33963 cornerBlock33964)
set_option maxRecDepth 20000 in
private theorem partners33966_7250 : (List.range' 7250 5).all (neighborCheck 33966)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33966_7255 : (List.range' 7255 5).all (neighborCheck 33966)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33966_7260 : (List.range' 7260 5).all (neighborCheck 33966)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33966_7265 : (List.range' 7265 3).all (neighborCheck 33966)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33966 : (List.range' 33966 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33966 7250 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7250 10 8
    (checked_append 7250 5 5 partners33966_7250 partners33966_7255)
    (checked_append 7260 5 3 partners33966_7260 partners33966_7265)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33967 : (List.range' 33967 2).all checkCoverage=true := indexed_coverage_range 33967 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33966 : (List.range' 33966 3).all checkCoverage=true :=
  (checked_append 33966 1 2 cornerCoverage33966 cornerBlock33967)
set_option maxRecDepth 20000 in
theorem coverRun33969 : (List.range' 33969 4).all checkCoverage=true := indexed_coverage_range 33969 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33973 : (List.range' 33973 5).all checkCoverage=true := indexed_coverage_range 33973 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33978 : (List.range' 33978 6).all checkCoverage=true := indexed_coverage_range 33978 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33984 : (List.range' 33984 9).all checkCoverage=true := indexed_coverage_range 33984 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33993 : (List.range' 33993 9).all checkCoverage=true := indexed_coverage_range 33993 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun34002 : (List.range' 34002 9).all checkCoverage=true := indexed_coverage_range 34002 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun34011 : (List.range' 34011 9).all checkCoverage=true := indexed_coverage_range 34011 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar62_24 (a : Nat) (lo : 33957≤a) (hi : a<34020) : checkCoverage a=true := by
  by_cases s33973 : a<33973
  ·
    by_cases s33963 : a<33963
    ·
      by_cases s33960 : a<33960
      ·
        exact List.all_eq_true.mp coverRun33957 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33966 : a<33966
      ·
        exact List.all_eq_true.mp coverRun33963 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33969 : a<33969
        ·
          exact List.all_eq_true.mp coverRun33966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33969 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33993 : a<33993
    ·
      by_cases s33978 : a<33978
      ·
        exact List.all_eq_true.mp coverRun33973 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33984 : a<33984
        ·
          exact List.all_eq_true.mp coverRun33978 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s34002 : a<34002
      ·
        exact List.all_eq_true.mp coverRun33993 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s34011 : a<34011
        ·
          exact List.all_eq_true.mp coverRun34002 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun34011 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
