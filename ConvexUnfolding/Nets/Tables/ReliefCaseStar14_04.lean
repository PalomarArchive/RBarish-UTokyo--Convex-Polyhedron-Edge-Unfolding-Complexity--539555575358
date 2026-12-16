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
private theorem partners7998_17287 : (List.range' 17287 5).all (neighborCheck 7998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7998_17292 : (List.range' 17292 5).all (neighborCheck 7998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7998_17297 : (List.range' 17297 5).all (neighborCheck 7998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7998_17302 : (List.range' 17302 10).all (neighborCheck 7998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7998_17312 : (List.range' 17312 10).all (neighborCheck 7998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7998_17322 : (List.range' 17322 10).all (neighborCheck 7998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7998_17332 : (List.range' 17332 10).all (neighborCheck 7998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7998_17342 : (List.range' 17342 10).all (neighborCheck 7998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7998_17352 : (List.range' 17352 10).all (neighborCheck 7998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7998_17362 : (List.range' 17362 3).all (neighborCheck 7998)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7998 : (List.range' 7998 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7998 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7998_17287 partners7998_17292)
      (checked_append 17297 5 20
        partners7998_17297
        (checked_append 17302 10 10 partners7998_17302 partners7998_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7998_17322 partners7998_17332)
      (checked_append 17342 10 13
        partners7998_17342
        (checked_append 17352 10 3 partners7998_17352 partners7998_17362)))))

theorem coverRun7998 : (List.range' 7998 1).all checkCoverage=true :=
  cornerCoverage7998
set_option maxRecDepth 20000 in
theorem coverRun7999 : (List.range' 7999 2).all checkCoverage=true := indexed_coverage_range 7999 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8001_17287 : (List.range' 17287 5).all (neighborCheck 8001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8001_17292 : (List.range' 17292 5).all (neighborCheck 8001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8001_17297 : (List.range' 17297 5).all (neighborCheck 8001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8001_17302 : (List.range' 17302 10).all (neighborCheck 8001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8001_17312 : (List.range' 17312 10).all (neighborCheck 8001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8001_17322 : (List.range' 17322 10).all (neighborCheck 8001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8001_17332 : (List.range' 17332 10).all (neighborCheck 8001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8001_17342 : (List.range' 17342 10).all (neighborCheck 8001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8001_17352 : (List.range' 17352 10).all (neighborCheck 8001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8001_17362 : (List.range' 17362 3).all (neighborCheck 8001)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8001 : (List.range' 8001 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8001 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8001_17287 partners8001_17292)
      (checked_append 17297 5 20
        partners8001_17297
        (checked_append 17302 10 10 partners8001_17302 partners8001_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8001_17322 partners8001_17332)
      (checked_append 17342 10 13
        partners8001_17342
        (checked_append 17352 10 3 partners8001_17352 partners8001_17362)))))

theorem coverRun8001 : (List.range' 8001 1).all checkCoverage=true :=
  cornerCoverage8001
set_option maxRecDepth 20000 in
theorem coverRun8002 : (List.range' 8002 2).all checkCoverage=true := indexed_coverage_range 8002 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8004_17287 : (List.range' 17287 5).all (neighborCheck 8004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8004_17292 : (List.range' 17292 5).all (neighborCheck 8004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8004_17297 : (List.range' 17297 5).all (neighborCheck 8004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8004_17302 : (List.range' 17302 10).all (neighborCheck 8004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8004_17312 : (List.range' 17312 10).all (neighborCheck 8004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8004_17322 : (List.range' 17322 10).all (neighborCheck 8004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8004_17332 : (List.range' 17332 10).all (neighborCheck 8004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8004_17342 : (List.range' 17342 10).all (neighborCheck 8004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8004_17352 : (List.range' 17352 10).all (neighborCheck 8004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8004_17362 : (List.range' 17362 3).all (neighborCheck 8004)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8004 : (List.range' 8004 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8004 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8004_17287 partners8004_17292)
      (checked_append 17297 5 20
        partners8004_17297
        (checked_append 17302 10 10 partners8004_17302 partners8004_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8004_17322 partners8004_17332)
      (checked_append 17342 10 13
        partners8004_17342
        (checked_append 17352 10 3 partners8004_17352 partners8004_17362)))))

theorem coverRun8004 : (List.range' 8004 1).all checkCoverage=true :=
  cornerCoverage8004
set_option maxRecDepth 20000 in
theorem coverRun8005 : (List.range' 8005 2).all checkCoverage=true := indexed_coverage_range 8005 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners8007_17287 : (List.range' 17287 5).all (neighborCheck 8007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8007_17292 : (List.range' 17292 5).all (neighborCheck 8007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8007_17297 : (List.range' 17297 5).all (neighborCheck 8007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8007_17302 : (List.range' 17302 10).all (neighborCheck 8007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8007_17312 : (List.range' 17312 10).all (neighborCheck 8007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8007_17322 : (List.range' 17322 10).all (neighborCheck 8007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8007_17332 : (List.range' 17332 10).all (neighborCheck 8007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8007_17342 : (List.range' 17342 10).all (neighborCheck 8007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8007_17352 : (List.range' 17352 10).all (neighborCheck 8007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners8007_17362 : (List.range' 17362 3).all (neighborCheck 8007)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage8007 : (List.range' 8007 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 8007 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners8007_17287 partners8007_17292)
      (checked_append 17297 5 20
        partners8007_17297
        (checked_append 17302 10 10 partners8007_17302 partners8007_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners8007_17322 partners8007_17332)
      (checked_append 17342 10 13
        partners8007_17342
        (checked_append 17352 10 3 partners8007_17352 partners8007_17362)))))

theorem coverRun8007 : (List.range' 8007 1).all checkCoverage=true :=
  cornerCoverage8007
set_option maxRecDepth 20000 in
theorem coverRun8008 : (List.range' 8008 16).all checkCoverage=true := indexed_coverage_range 8008 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8024 : (List.range' 8024 16).all checkCoverage=true := indexed_coverage_range 8024 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8040 : (List.range' 8040 16).all checkCoverage=true := indexed_coverage_range 8040 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8056 : (List.range' 8056 16).all checkCoverage=true := indexed_coverage_range 8056 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8072 : (List.range' 8072 16).all checkCoverage=true := indexed_coverage_range 8072 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8088 : (List.range' 8088 12).all checkCoverage=true := indexed_coverage_range 8088 12 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar14_4 (a : Nat) (lo : 7998≤a) (hi : a<8100) : checkCoverage a=true := by
  by_cases s8007 : a<8007
  ·
    by_cases s8002 : a<8002
    ·
      by_cases s7999 : a<7999
      ·
        exact List.all_eq_true.mp coverRun7998 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8001 : a<8001
        ·
          exact List.all_eq_true.mp coverRun7999 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8001 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8004 : a<8004
      ·
        exact List.all_eq_true.mp coverRun8002 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8005 : a<8005
        ·
          exact List.all_eq_true.mp coverRun8004 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8005 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8040 : a<8040
    ·
      by_cases s8008 : a<8008
      ·
        exact List.all_eq_true.mp coverRun8007 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8024 : a<8024
        ·
          exact List.all_eq_true.mp coverRun8008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8072 : a<8072
      ·
        by_cases s8056 : a<8056
        ·
          exact List.all_eq_true.mp coverRun8040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8088 : a<8088
        ·
          exact List.all_eq_true.mp coverRun8072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8088 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
