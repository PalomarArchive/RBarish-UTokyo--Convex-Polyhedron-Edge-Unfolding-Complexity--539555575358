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
theorem coverRun7740 : (List.range' 7740 16).all checkCoverage=true := indexed_coverage_range 7740 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7756 : (List.range' 7756 16).all checkCoverage=true := indexed_coverage_range 7756 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7772 : (List.range' 7772 16).all checkCoverage=true := indexed_coverage_range 7772 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7788 : (List.range' 7788 16).all checkCoverage=true := indexed_coverage_range 7788 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7804 : (List.range' 7804 16).all checkCoverage=true := indexed_coverage_range 7804 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7820 : (List.range' 7820 16).all checkCoverage=true := indexed_coverage_range 7820 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7836 : (List.range' 7836 16).all checkCoverage=true := indexed_coverage_range 7836 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7852 : (List.range' 7852 16).all checkCoverage=true := indexed_coverage_range 7852 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7868 : (List.range' 7868 16).all checkCoverage=true := indexed_coverage_range 7868 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7884 : (List.range' 7884 16).all checkCoverage=true := indexed_coverage_range 7884 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7900 : (List.range' 7900 7).all checkCoverage=true := indexed_coverage_range 7900 7 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7907_17287 : (List.range' 17287 5).all (neighborCheck 7907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7907_17292 : (List.range' 17292 5).all (neighborCheck 7907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7907_17297 : (List.range' 17297 5).all (neighborCheck 7907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7907_17302 : (List.range' 17302 10).all (neighborCheck 7907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7907_17312 : (List.range' 17312 10).all (neighborCheck 7907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7907_17322 : (List.range' 17322 10).all (neighborCheck 7907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7907_17332 : (List.range' 17332 10).all (neighborCheck 7907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7907_17342 : (List.range' 17342 10).all (neighborCheck 7907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7907_17352 : (List.range' 17352 10).all (neighborCheck 7907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7907_17362 : (List.range' 17362 3).all (neighborCheck 7907)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7907 : (List.range' 7907 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7907 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7907_17287 partners7907_17292)
      (checked_append 17297 5 20
        partners7907_17297
        (checked_append 17302 10 10 partners7907_17302 partners7907_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7907_17322 partners7907_17332)
      (checked_append 17342 10 13
        partners7907_17342
        (checked_append 17352 10 3 partners7907_17352 partners7907_17362)))))

theorem coverRun7907 : (List.range' 7907 1).all checkCoverage=true :=
  cornerCoverage7907
set_option maxRecDepth 20000 in
theorem coverRun7908 : (List.range' 7908 12).all checkCoverage=true := indexed_coverage_range 7908 12 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar14_1 (a : Nat) (lo : 7740≤a) (hi : a<7920) : checkCoverage a=true := by
  by_cases s7836 : a<7836
  ·
    by_cases s7788 : a<7788
    ·
      by_cases s7756 : a<7756
      ·
        exact List.all_eq_true.mp coverRun7740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7772 : a<7772
        ·
          exact List.all_eq_true.mp coverRun7756 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7772 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7804 : a<7804
      ·
        exact List.all_eq_true.mp coverRun7788 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7820 : a<7820
        ·
          exact List.all_eq_true.mp coverRun7804 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7884 : a<7884
    ·
      by_cases s7852 : a<7852
      ·
        exact List.all_eq_true.mp coverRun7836 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7868 : a<7868
        ·
          exact List.all_eq_true.mp coverRun7852 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7868 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7907 : a<7907
      ·
        by_cases s7900 : a<7900
        ·
          exact List.all_eq_true.mp coverRun7884 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7908 : a<7908
        ·
          exact List.all_eq_true.mp coverRun7907 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
