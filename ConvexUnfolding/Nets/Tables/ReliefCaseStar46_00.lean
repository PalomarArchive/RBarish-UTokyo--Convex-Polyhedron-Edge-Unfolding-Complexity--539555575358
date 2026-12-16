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
theorem coverRun24840 : (List.range' 24840 16).all checkCoverage=true := indexed_coverage_range 24840 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun24856 : (List.range' 24856 16).all checkCoverage=true := indexed_coverage_range 24856 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun24872 : (List.range' 24872 16).all checkCoverage=true := indexed_coverage_range 24872 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun24888 : (List.range' 24888 16).all checkCoverage=true := indexed_coverage_range 24888 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun24904 : (List.range' 24904 16).all checkCoverage=true := indexed_coverage_range 24904 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun24920 : (List.range' 24920 16).all checkCoverage=true := indexed_coverage_range 24920 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun24936 : (List.range' 24936 16).all checkCoverage=true := indexed_coverage_range 24936 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun24952 : (List.range' 24952 16).all checkCoverage=true := indexed_coverage_range 24952 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun24968 : (List.range' 24968 16).all checkCoverage=true := indexed_coverage_range 24968 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun24984 : (List.range' 24984 16).all checkCoverage=true := indexed_coverage_range 24984 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25000 : (List.range' 25000 16).all checkCoverage=true := indexed_coverage_range 25000 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25016 : (List.range' 25016 4).all checkCoverage=true := indexed_coverage_range 25016 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar46_0 (a : Nat) (lo : 24840≤a) (hi : a<25020) : checkCoverage a=true := by
  by_cases s24936 : a<24936
  ·
    by_cases s24888 : a<24888
    ·
      by_cases s24856 : a<24856
      ·
        exact List.all_eq_true.mp coverRun24840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24872 : a<24872
        ·
          exact List.all_eq_true.mp coverRun24856 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun24872 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s24904 : a<24904
      ·
        exact List.all_eq_true.mp coverRun24888 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24920 : a<24920
        ·
          exact List.all_eq_true.mp coverRun24904 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun24920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s24984 : a<24984
    ·
      by_cases s24952 : a<24952
      ·
        exact List.all_eq_true.mp coverRun24936 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24968 : a<24968
        ·
          exact List.all_eq_true.mp coverRun24952 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun24968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25000 : a<25000
      ·
        exact List.all_eq_true.mp coverRun24984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25016 : a<25016
        ·
          exact List.all_eq_true.mp coverRun25000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25016 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
