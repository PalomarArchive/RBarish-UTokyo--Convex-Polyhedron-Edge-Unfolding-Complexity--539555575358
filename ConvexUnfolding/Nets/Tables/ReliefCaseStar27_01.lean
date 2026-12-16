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
theorem coverRun14760 : (List.range' 14760 16).all checkCoverage=true := indexed_coverage_range 14760 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14776 : (List.range' 14776 16).all checkCoverage=true := indexed_coverage_range 14776 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14792 : (List.range' 14792 16).all checkCoverage=true := indexed_coverage_range 14792 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14808 : (List.range' 14808 16).all checkCoverage=true := indexed_coverage_range 14808 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14824 : (List.range' 14824 16).all checkCoverage=true := indexed_coverage_range 14824 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14840 : (List.range' 14840 16).all checkCoverage=true := indexed_coverage_range 14840 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14856 : (List.range' 14856 16).all checkCoverage=true := indexed_coverage_range 14856 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14872 : (List.range' 14872 16).all checkCoverage=true := indexed_coverage_range 14872 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14888 : (List.range' 14888 16).all checkCoverage=true := indexed_coverage_range 14888 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14904 : (List.range' 14904 16).all checkCoverage=true := indexed_coverage_range 14904 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14920 : (List.range' 14920 16).all checkCoverage=true := indexed_coverage_range 14920 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14936 : (List.range' 14936 3).all checkCoverage=true := indexed_coverage_range 14936 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners14939_17365 : (List.range' 17365 6).all (neighborCheck 14939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14939_17371 : (List.range' 17371 10).all (neighborCheck 14939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14939_17381 : (List.range' 17381 10).all (neighborCheck 14939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14939_17391 : (List.range' 17391 10).all (neighborCheck 14939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14939_17401 : (List.range' 17401 10).all (neighborCheck 14939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14939_17411 : (List.range' 17411 10).all (neighborCheck 14939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14939_17421 : (List.range' 17421 10).all (neighborCheck 14939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14939_17431 : (List.range' 17431 10).all (neighborCheck 14939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14939_17441 : (List.range' 17441 10).all (neighborCheck 14939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14939_17451 : (List.range' 17451 9).all (neighborCheck 14939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14939 : (List.range' 14939 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14939 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14939_17365 partners14939_17371)
      (checked_append 17381 10 20
        partners14939_17381
        (checked_append 17391 10 10 partners14939_17391 partners14939_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14939_17411 partners14939_17421)
      (checked_append 17431 10 19
        partners14939_17431
        (checked_append 17441 10 9 partners14939_17441 partners14939_17451)))))

theorem coverRun14939 : (List.range' 14939 1).all checkCoverage=true :=
  cornerCoverage14939
theorem coverageStar27_1 (a : Nat) (lo : 14760≤a) (hi : a<14940) : checkCoverage a=true := by
  by_cases s14856 : a<14856
  ·
    by_cases s14808 : a<14808
    ·
      by_cases s14776 : a<14776
      ·
        exact List.all_eq_true.mp coverRun14760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14792 : a<14792
        ·
          exact List.all_eq_true.mp coverRun14776 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14792 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14824 : a<14824
      ·
        exact List.all_eq_true.mp coverRun14808 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14840 : a<14840
        ·
          exact List.all_eq_true.mp coverRun14824 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14904 : a<14904
    ·
      by_cases s14872 : a<14872
      ·
        exact List.all_eq_true.mp coverRun14856 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14888 : a<14888
        ·
          exact List.all_eq_true.mp coverRun14872 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14888 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14936 : a<14936
      ·
        by_cases s14920 : a<14920
        ·
          exact List.all_eq_true.mp coverRun14904 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14939 : a<14939
        ·
          exact List.all_eq_true.mp coverRun14936 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14939 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
