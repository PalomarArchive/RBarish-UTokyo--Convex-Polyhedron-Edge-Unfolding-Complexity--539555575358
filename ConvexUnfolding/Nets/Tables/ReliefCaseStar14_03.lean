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
private theorem partners7980_17287 : (List.range' 17287 5).all (neighborCheck 7980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7980_17292 : (List.range' 17292 5).all (neighborCheck 7980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7980_17297 : (List.range' 17297 5).all (neighborCheck 7980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7980_17302 : (List.range' 17302 10).all (neighborCheck 7980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7980_17312 : (List.range' 17312 10).all (neighborCheck 7980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7980_17322 : (List.range' 17322 10).all (neighborCheck 7980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7980_17332 : (List.range' 17332 10).all (neighborCheck 7980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7980_17342 : (List.range' 17342 10).all (neighborCheck 7980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7980_17352 : (List.range' 17352 10).all (neighborCheck 7980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7980_17362 : (List.range' 17362 3).all (neighborCheck 7980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7980 : (List.range' 7980 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7980 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7980_17287 partners7980_17292)
      (checked_append 17297 5 20
        partners7980_17297
        (checked_append 17302 10 10 partners7980_17302 partners7980_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7980_17322 partners7980_17332)
      (checked_append 17342 10 13
        partners7980_17342
        (checked_append 17352 10 3 partners7980_17352 partners7980_17362)))))

theorem coverRun7980 : (List.range' 7980 1).all checkCoverage=true :=
  cornerCoverage7980
set_option maxRecDepth 20000 in
theorem coverRun7981 : (List.range' 7981 2).all checkCoverage=true := indexed_coverage_range 7981 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7983_17287 : (List.range' 17287 5).all (neighborCheck 7983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7983_17292 : (List.range' 17292 5).all (neighborCheck 7983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7983_17297 : (List.range' 17297 5).all (neighborCheck 7983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7983_17302 : (List.range' 17302 10).all (neighborCheck 7983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7983_17312 : (List.range' 17312 10).all (neighborCheck 7983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7983_17322 : (List.range' 17322 10).all (neighborCheck 7983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7983_17332 : (List.range' 17332 10).all (neighborCheck 7983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7983_17342 : (List.range' 17342 10).all (neighborCheck 7983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7983_17352 : (List.range' 17352 10).all (neighborCheck 7983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7983_17362 : (List.range' 17362 3).all (neighborCheck 7983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7983 : (List.range' 7983 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7983 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7983_17287 partners7983_17292)
      (checked_append 17297 5 20
        partners7983_17297
        (checked_append 17302 10 10 partners7983_17302 partners7983_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7983_17322 partners7983_17332)
      (checked_append 17342 10 13
        partners7983_17342
        (checked_append 17352 10 3 partners7983_17352 partners7983_17362)))))

theorem coverRun7983 : (List.range' 7983 1).all checkCoverage=true :=
  cornerCoverage7983
set_option maxRecDepth 20000 in
theorem coverRun7984 : (List.range' 7984 2).all checkCoverage=true := indexed_coverage_range 7984 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7986_17287 : (List.range' 17287 5).all (neighborCheck 7986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7986_17292 : (List.range' 17292 5).all (neighborCheck 7986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7986_17297 : (List.range' 17297 5).all (neighborCheck 7986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7986_17302 : (List.range' 17302 10).all (neighborCheck 7986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7986_17312 : (List.range' 17312 10).all (neighborCheck 7986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7986_17322 : (List.range' 17322 10).all (neighborCheck 7986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7986_17332 : (List.range' 17332 10).all (neighborCheck 7986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7986_17342 : (List.range' 17342 10).all (neighborCheck 7986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7986_17352 : (List.range' 17352 10).all (neighborCheck 7986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7986_17362 : (List.range' 17362 3).all (neighborCheck 7986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7986 : (List.range' 7986 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7986 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7986_17287 partners7986_17292)
      (checked_append 17297 5 20
        partners7986_17297
        (checked_append 17302 10 10 partners7986_17302 partners7986_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7986_17322 partners7986_17332)
      (checked_append 17342 10 13
        partners7986_17342
        (checked_append 17352 10 3 partners7986_17352 partners7986_17362)))))

theorem coverRun7986 : (List.range' 7986 1).all checkCoverage=true :=
  cornerCoverage7986
set_option maxRecDepth 20000 in
theorem coverRun7987 : (List.range' 7987 2).all checkCoverage=true := indexed_coverage_range 7987 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7989_17287 : (List.range' 17287 5).all (neighborCheck 7989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7989_17292 : (List.range' 17292 5).all (neighborCheck 7989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7989_17297 : (List.range' 17297 5).all (neighborCheck 7989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7989_17302 : (List.range' 17302 10).all (neighborCheck 7989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7989_17312 : (List.range' 17312 10).all (neighborCheck 7989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7989_17322 : (List.range' 17322 10).all (neighborCheck 7989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7989_17332 : (List.range' 17332 10).all (neighborCheck 7989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7989_17342 : (List.range' 17342 10).all (neighborCheck 7989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7989_17352 : (List.range' 17352 10).all (neighborCheck 7989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7989_17362 : (List.range' 17362 3).all (neighborCheck 7989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7989 : (List.range' 7989 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7989 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7989_17287 partners7989_17292)
      (checked_append 17297 5 20
        partners7989_17297
        (checked_append 17302 10 10 partners7989_17302 partners7989_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7989_17322 partners7989_17332)
      (checked_append 17342 10 13
        partners7989_17342
        (checked_append 17352 10 3 partners7989_17352 partners7989_17362)))))

theorem coverRun7989 : (List.range' 7989 1).all checkCoverage=true :=
  cornerCoverage7989
set_option maxRecDepth 20000 in
theorem coverRun7990 : (List.range' 7990 2).all checkCoverage=true := indexed_coverage_range 7990 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7992_17287 : (List.range' 17287 5).all (neighborCheck 7992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7992_17292 : (List.range' 17292 5).all (neighborCheck 7992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7992_17297 : (List.range' 17297 5).all (neighborCheck 7992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7992_17302 : (List.range' 17302 10).all (neighborCheck 7992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7992_17312 : (List.range' 17312 10).all (neighborCheck 7992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7992_17322 : (List.range' 17322 10).all (neighborCheck 7992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7992_17332 : (List.range' 17332 10).all (neighborCheck 7992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7992_17342 : (List.range' 17342 10).all (neighborCheck 7992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7992_17352 : (List.range' 17352 10).all (neighborCheck 7992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7992_17362 : (List.range' 17362 3).all (neighborCheck 7992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7992 : (List.range' 7992 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7992 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7992_17287 partners7992_17292)
      (checked_append 17297 5 20
        partners7992_17297
        (checked_append 17302 10 10 partners7992_17302 partners7992_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7992_17322 partners7992_17332)
      (checked_append 17342 10 13
        partners7992_17342
        (checked_append 17352 10 3 partners7992_17352 partners7992_17362)))))

theorem coverRun7992 : (List.range' 7992 1).all checkCoverage=true :=
  cornerCoverage7992
set_option maxRecDepth 20000 in
theorem coverRun7993 : (List.range' 7993 2).all checkCoverage=true := indexed_coverage_range 7993 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7995_17287 : (List.range' 17287 5).all (neighborCheck 7995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7995_17292 : (List.range' 17292 5).all (neighborCheck 7995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7995_17297 : (List.range' 17297 5).all (neighborCheck 7995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7995_17302 : (List.range' 17302 10).all (neighborCheck 7995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7995_17312 : (List.range' 17312 10).all (neighborCheck 7995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7995_17322 : (List.range' 17322 10).all (neighborCheck 7995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7995_17332 : (List.range' 17332 10).all (neighborCheck 7995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7995_17342 : (List.range' 17342 10).all (neighborCheck 7995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7995_17352 : (List.range' 17352 10).all (neighborCheck 7995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7995_17362 : (List.range' 17362 3).all (neighborCheck 7995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7995 : (List.range' 7995 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7995 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7995_17287 partners7995_17292)
      (checked_append 17297 5 20
        partners7995_17297
        (checked_append 17302 10 10 partners7995_17302 partners7995_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7995_17322 partners7995_17332)
      (checked_append 17342 10 13
        partners7995_17342
        (checked_append 17352 10 3 partners7995_17352 partners7995_17362)))))

theorem coverRun7995 : (List.range' 7995 1).all checkCoverage=true :=
  cornerCoverage7995
set_option maxRecDepth 20000 in
theorem coverRun7996 : (List.range' 7996 2).all checkCoverage=true := indexed_coverage_range 7996 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar14_3 (a : Nat) (lo : 7980≤a) (hi : a<7998) : checkCoverage a=true := by
  by_cases s7989 : a<7989
  ·
    by_cases s7984 : a<7984
    ·
      by_cases s7981 : a<7981
      ·
        exact List.all_eq_true.mp coverRun7980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7983 : a<7983
        ·
          exact List.all_eq_true.mp coverRun7981 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7983 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7986 : a<7986
      ·
        exact List.all_eq_true.mp coverRun7984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7987 : a<7987
        ·
          exact List.all_eq_true.mp coverRun7986 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7987 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7993 : a<7993
    ·
      by_cases s7990 : a<7990
      ·
        exact List.all_eq_true.mp coverRun7989 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7992 : a<7992
        ·
          exact List.all_eq_true.mp coverRun7990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7995 : a<7995
      ·
        exact List.all_eq_true.mp coverRun7993 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7996 : a<7996
        ·
          exact List.all_eq_true.mp coverRun7995 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7996 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
