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
theorem coverRun7920 : (List.range' 7920 7).all checkCoverage=true := indexed_coverage_range 7920 7 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7927_17287 : (List.range' 17287 5).all (neighborCheck 7927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7927_17292 : (List.range' 17292 5).all (neighborCheck 7927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7927_17297 : (List.range' 17297 5).all (neighborCheck 7927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7927_17302 : (List.range' 17302 10).all (neighborCheck 7927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7927_17312 : (List.range' 17312 10).all (neighborCheck 7927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7927_17322 : (List.range' 17322 10).all (neighborCheck 7927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7927_17332 : (List.range' 17332 10).all (neighborCheck 7927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7927_17342 : (List.range' 17342 10).all (neighborCheck 7927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7927_17352 : (List.range' 17352 10).all (neighborCheck 7927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7927_17362 : (List.range' 17362 3).all (neighborCheck 7927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7927 : (List.range' 7927 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7927 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7927_17287 partners7927_17292)
      (checked_append 17297 5 20
        partners7927_17297
        (checked_append 17302 10 10 partners7927_17302 partners7927_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7927_17322 partners7927_17332)
      (checked_append 17342 10 13
        partners7927_17342
        (checked_append 17352 10 3 partners7927_17352 partners7927_17362)))))

theorem coverRun7927 : (List.range' 7927 1).all checkCoverage=true :=
  cornerCoverage7927
set_option maxRecDepth 20000 in
theorem coverRun7928 : (List.range' 7928 16).all checkCoverage=true := indexed_coverage_range 7928 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7944 : (List.range' 7944 16).all checkCoverage=true := indexed_coverage_range 7944 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7960 : (List.range' 7960 5).all checkCoverage=true := indexed_coverage_range 7960 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7965_17287 : (List.range' 17287 5).all (neighborCheck 7965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7965_17292 : (List.range' 17292 5).all (neighborCheck 7965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7965_17297 : (List.range' 17297 5).all (neighborCheck 7965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7965_17302 : (List.range' 17302 10).all (neighborCheck 7965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7965_17312 : (List.range' 17312 10).all (neighborCheck 7965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7965_17322 : (List.range' 17322 10).all (neighborCheck 7965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7965_17332 : (List.range' 17332 10).all (neighborCheck 7965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7965_17342 : (List.range' 17342 10).all (neighborCheck 7965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7965_17352 : (List.range' 17352 10).all (neighborCheck 7965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7965_17362 : (List.range' 17362 3).all (neighborCheck 7965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7965 : (List.range' 7965 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7965 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7965_17287 partners7965_17292)
      (checked_append 17297 5 20
        partners7965_17297
        (checked_append 17302 10 10 partners7965_17302 partners7965_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7965_17322 partners7965_17332)
      (checked_append 17342 10 13
        partners7965_17342
        (checked_append 17352 10 3 partners7965_17352 partners7965_17362)))))

theorem coverRun7965 : (List.range' 7965 1).all checkCoverage=true :=
  cornerCoverage7965
set_option maxRecDepth 20000 in
theorem coverRun7966 : (List.range' 7966 2).all checkCoverage=true := indexed_coverage_range 7966 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7968_17287 : (List.range' 17287 5).all (neighborCheck 7968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7968_17292 : (List.range' 17292 5).all (neighborCheck 7968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7968_17297 : (List.range' 17297 5).all (neighborCheck 7968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7968_17302 : (List.range' 17302 10).all (neighborCheck 7968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7968_17312 : (List.range' 17312 10).all (neighborCheck 7968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7968_17322 : (List.range' 17322 10).all (neighborCheck 7968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7968_17332 : (List.range' 17332 10).all (neighborCheck 7968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7968_17342 : (List.range' 17342 10).all (neighborCheck 7968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7968_17352 : (List.range' 17352 10).all (neighborCheck 7968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7968_17362 : (List.range' 17362 3).all (neighborCheck 7968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7968 : (List.range' 7968 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7968 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7968_17287 partners7968_17292)
      (checked_append 17297 5 20
        partners7968_17297
        (checked_append 17302 10 10 partners7968_17302 partners7968_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7968_17322 partners7968_17332)
      (checked_append 17342 10 13
        partners7968_17342
        (checked_append 17352 10 3 partners7968_17352 partners7968_17362)))))

theorem coverRun7968 : (List.range' 7968 1).all checkCoverage=true :=
  cornerCoverage7968
set_option maxRecDepth 20000 in
theorem coverRun7969 : (List.range' 7969 2).all checkCoverage=true := indexed_coverage_range 7969 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7971_17287 : (List.range' 17287 5).all (neighborCheck 7971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7971_17292 : (List.range' 17292 5).all (neighborCheck 7971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7971_17297 : (List.range' 17297 5).all (neighborCheck 7971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7971_17302 : (List.range' 17302 10).all (neighborCheck 7971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7971_17312 : (List.range' 17312 10).all (neighborCheck 7971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7971_17322 : (List.range' 17322 10).all (neighborCheck 7971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7971_17332 : (List.range' 17332 10).all (neighborCheck 7971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7971_17342 : (List.range' 17342 10).all (neighborCheck 7971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7971_17352 : (List.range' 17352 10).all (neighborCheck 7971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7971_17362 : (List.range' 17362 3).all (neighborCheck 7971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7971 : (List.range' 7971 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7971 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7971_17287 partners7971_17292)
      (checked_append 17297 5 20
        partners7971_17297
        (checked_append 17302 10 10 partners7971_17302 partners7971_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7971_17322 partners7971_17332)
      (checked_append 17342 10 13
        partners7971_17342
        (checked_append 17352 10 3 partners7971_17352 partners7971_17362)))))

theorem coverRun7971 : (List.range' 7971 1).all checkCoverage=true :=
  cornerCoverage7971
set_option maxRecDepth 20000 in
theorem coverRun7972 : (List.range' 7972 2).all checkCoverage=true := indexed_coverage_range 7972 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7974_17287 : (List.range' 17287 5).all (neighborCheck 7974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7974_17292 : (List.range' 17292 5).all (neighborCheck 7974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7974_17297 : (List.range' 17297 5).all (neighborCheck 7974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7974_17302 : (List.range' 17302 10).all (neighborCheck 7974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7974_17312 : (List.range' 17312 10).all (neighborCheck 7974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7974_17322 : (List.range' 17322 10).all (neighborCheck 7974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7974_17332 : (List.range' 17332 10).all (neighborCheck 7974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7974_17342 : (List.range' 17342 10).all (neighborCheck 7974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7974_17352 : (List.range' 17352 10).all (neighborCheck 7974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7974_17362 : (List.range' 17362 3).all (neighborCheck 7974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7974 : (List.range' 7974 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7974 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7974_17287 partners7974_17292)
      (checked_append 17297 5 20
        partners7974_17297
        (checked_append 17302 10 10 partners7974_17302 partners7974_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7974_17322 partners7974_17332)
      (checked_append 17342 10 13
        partners7974_17342
        (checked_append 17352 10 3 partners7974_17352 partners7974_17362)))))

theorem coverRun7974 : (List.range' 7974 1).all checkCoverage=true :=
  cornerCoverage7974
set_option maxRecDepth 20000 in
theorem coverRun7975 : (List.range' 7975 2).all checkCoverage=true := indexed_coverage_range 7975 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners7977_17287 : (List.range' 17287 5).all (neighborCheck 7977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7977_17292 : (List.range' 17292 5).all (neighborCheck 7977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7977_17297 : (List.range' 17297 5).all (neighborCheck 7977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7977_17302 : (List.range' 17302 10).all (neighborCheck 7977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7977_17312 : (List.range' 17312 10).all (neighborCheck 7977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7977_17322 : (List.range' 17322 10).all (neighborCheck 7977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7977_17332 : (List.range' 17332 10).all (neighborCheck 7977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7977_17342 : (List.range' 17342 10).all (neighborCheck 7977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7977_17352 : (List.range' 17352 10).all (neighborCheck 7977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners7977_17362 : (List.range' 17362 3).all (neighborCheck 7977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage7977 : (List.range' 7977 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 7977 17287 78 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17287 35 43
    (checked_append 17287 10 25
      (checked_append 17287 5 5 partners7977_17287 partners7977_17292)
      (checked_append 17297 5 20
        partners7977_17297
        (checked_append 17302 10 10 partners7977_17302 partners7977_17312)))
    (checked_append 17322 20 23
      (checked_append 17322 10 10 partners7977_17322 partners7977_17332)
      (checked_append 17342 10 13
        partners7977_17342
        (checked_append 17352 10 3 partners7977_17352 partners7977_17362)))))

theorem coverRun7977 : (List.range' 7977 1).all checkCoverage=true :=
  cornerCoverage7977
set_option maxRecDepth 20000 in
theorem coverRun7978 : (List.range' 7978 2).all checkCoverage=true := indexed_coverage_range 7978 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar14_2 (a : Nat) (lo : 7920≤a) (hi : a<7980) : checkCoverage a=true := by
  by_cases s7968 : a<7968
  ·
    by_cases s7944 : a<7944
    ·
      by_cases s7927 : a<7927
      ·
        exact List.all_eq_true.mp coverRun7920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7928 : a<7928
        ·
          exact List.all_eq_true.mp coverRun7927 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7928 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7965 : a<7965
      ·
        by_cases s7960 : a<7960
        ·
          exact List.all_eq_true.mp coverRun7944 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7966 : a<7966
        ·
          exact List.all_eq_true.mp coverRun7965 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7974 : a<7974
    ·
      by_cases s7971 : a<7971
      ·
        by_cases s7969 : a<7969
        ·
          exact List.all_eq_true.mp coverRun7968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7969 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7972 : a<7972
        ·
          exact List.all_eq_true.mp coverRun7971 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7972 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7977 : a<7977
      ·
        by_cases s7975 : a<7975
        ·
          exact List.all_eq_true.mp coverRun7974 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7975 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7978 : a<7978
        ·
          exact List.all_eq_true.mp coverRun7977 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7978 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
