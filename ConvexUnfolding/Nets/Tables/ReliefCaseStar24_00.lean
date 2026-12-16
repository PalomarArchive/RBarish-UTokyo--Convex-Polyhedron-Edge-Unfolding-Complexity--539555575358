module
public import ConvexUnfolding.Nets.Tables.ReliefLookupPair
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners
public import ConvexUnfolding.Nets.Tables.ReliefContactCoverageCheck
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem coverRun12960 : (List.range' 12960 16).all checkCoverage=true := indexed_coverage_range 12960 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun12976 : (List.range' 12976 16).all checkCoverage=true := indexed_coverage_range 12976 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun12992 : (List.range' 12992 16).all checkCoverage=true := indexed_coverage_range 12992 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13008 : (List.range' 13008 16).all checkCoverage=true := indexed_coverage_range 13008 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13024 : (List.range' 13024 16).all checkCoverage=true := indexed_coverage_range 13024 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13040 : (List.range' 13040 16).all checkCoverage=true := indexed_coverage_range 13040 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13056 : (List.range' 13056 16).all checkCoverage=true := indexed_coverage_range 13056 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13072 : (List.range' 13072 16).all checkCoverage=true := indexed_coverage_range 13072 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13088 : (List.range' 13088 16).all checkCoverage=true := indexed_coverage_range 13088 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13104 : (List.range' 13104 16).all checkCoverage=true := indexed_coverage_range 13104 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13120 : (List.range' 13120 16).all checkCoverage=true := indexed_coverage_range 13120 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13136 : (List.range' 13136 4).all checkCoverage=true := indexed_coverage_range 13136 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar24_0 (a : Nat) (lo : 12960≤a) (hi : a<13140) : checkCoverage a=true := by
  by_cases s13056 : a<13056
  ·
    by_cases s13008 : a<13008
    ·
      by_cases s12976 : a<12976
      ·
        exact List.all_eq_true.mp coverRun12960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12992 : a<12992
        ·
          exact List.all_eq_true.mp coverRun12976 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun12992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13024 : a<13024
      ·
        exact List.all_eq_true.mp coverRun13008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13040 : a<13040
        ·
          exact List.all_eq_true.mp coverRun13024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13104 : a<13104
    ·
      by_cases s13072 : a<13072
      ·
        exact List.all_eq_true.mp coverRun13056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13088 : a<13088
        ·
          exact List.all_eq_true.mp coverRun13072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13088 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13120 : a<13120
      ·
        exact List.all_eq_true.mp coverRun13104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13136 : a<13136
        ·
          exact List.all_eq_true.mp coverRun13120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13136 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
