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
private theorem partners14997_17365 : (List.range' 17365 6).all (neighborCheck 14997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14997_17371 : (List.range' 17371 10).all (neighborCheck 14997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14997_17381 : (List.range' 17381 10).all (neighborCheck 14997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14997_17391 : (List.range' 17391 10).all (neighborCheck 14997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14997_17401 : (List.range' 17401 10).all (neighborCheck 14997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14997_17411 : (List.range' 17411 10).all (neighborCheck 14997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14997_17421 : (List.range' 17421 10).all (neighborCheck 14997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14997_17431 : (List.range' 17431 10).all (neighborCheck 14997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14997_17441 : (List.range' 17441 10).all (neighborCheck 14997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners14997_17451 : (List.range' 17451 9).all (neighborCheck 14997)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage14997 : (List.range' 14997 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 14997 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 16 30
      (checked_append 17365 6 10 partners14997_17365 partners14997_17371)
      (checked_append 17381 10 20
        partners14997_17381
        (checked_append 17391 10 10 partners14997_17391 partners14997_17401)))
    (checked_append 17411 20 29
      (checked_append 17411 10 10 partners14997_17411 partners14997_17421)
      (checked_append 17431 10 19
        partners14997_17431
        (checked_append 17441 10 9 partners14997_17441 partners14997_17451)))))

theorem coverRun14997 : (List.range' 14997 1).all checkCoverage=true :=
  cornerCoverage14997
set_option maxRecDepth 20000 in
theorem coverRun14998 : (List.range' 14998 16).all checkCoverage=true := indexed_coverage_range 14998 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun15014 : (List.range' 15014 16).all checkCoverage=true := indexed_coverage_range 15014 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun15030 : (List.range' 15030 16).all checkCoverage=true := indexed_coverage_range 15030 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun15046 : (List.range' 15046 16).all checkCoverage=true := indexed_coverage_range 15046 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun15062 : (List.range' 15062 16).all checkCoverage=true := indexed_coverage_range 15062 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun15078 : (List.range' 15078 16).all checkCoverage=true := indexed_coverage_range 15078 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun15094 : (List.range' 15094 16).all checkCoverage=true := indexed_coverage_range 15094 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun15110 : (List.range' 15110 10).all checkCoverage=true := indexed_coverage_range 15110 10 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar27_4 (a : Nat) (lo : 14997≤a) (hi : a<15120) : checkCoverage a=true := by
  by_cases s15046 : a<15046
  ·
    by_cases s15014 : a<15014
    ·
      by_cases s14998 : a<14998
      ·
        exact List.all_eq_true.mp coverRun14997 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun14998 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15030 : a<15030
      ·
        exact List.all_eq_true.mp coverRun15014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun15030 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s15078 : a<15078
    ·
      by_cases s15062 : a<15062
      ·
        exact List.all_eq_true.mp coverRun15046 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun15062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15094 : a<15094
      ·
        exact List.all_eq_true.mp coverRun15078 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15110 : a<15110
        ·
          exact List.all_eq_true.mp coverRun15094 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun15110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
