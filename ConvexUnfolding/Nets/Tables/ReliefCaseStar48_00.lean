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
theorem coverRun25920 : (List.range' 25920 16).all checkCoverage=true := indexed_coverage_range 25920 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25936 : (List.range' 25936 16).all checkCoverage=true := indexed_coverage_range 25936 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25952 : (List.range' 25952 16).all checkCoverage=true := indexed_coverage_range 25952 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25968 : (List.range' 25968 16).all checkCoverage=true := indexed_coverage_range 25968 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25984 : (List.range' 25984 16).all checkCoverage=true := indexed_coverage_range 25984 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26000 : (List.range' 26000 16).all checkCoverage=true := indexed_coverage_range 26000 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26016 : (List.range' 26016 16).all checkCoverage=true := indexed_coverage_range 26016 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26032 : (List.range' 26032 16).all checkCoverage=true := indexed_coverage_range 26032 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26048 : (List.range' 26048 16).all checkCoverage=true := indexed_coverage_range 26048 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26064 : (List.range' 26064 16).all checkCoverage=true := indexed_coverage_range 26064 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26080 : (List.range' 26080 16).all checkCoverage=true := indexed_coverage_range 26080 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26096 : (List.range' 26096 4).all checkCoverage=true := indexed_coverage_range 26096 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar48_0 (a : Nat) (lo : 25920≤a) (hi : a<26100) : checkCoverage a=true := by
  by_cases s26016 : a<26016
  ·
    by_cases s25968 : a<25968
    ·
      by_cases s25936 : a<25936
      ·
        exact List.all_eq_true.mp coverRun25920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25952 : a<25952
        ·
          exact List.all_eq_true.mp coverRun25936 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25952 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25984 : a<25984
      ·
        exact List.all_eq_true.mp coverRun25968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26000 : a<26000
        ·
          exact List.all_eq_true.mp coverRun25984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26064 : a<26064
    ·
      by_cases s26032 : a<26032
      ·
        exact List.all_eq_true.mp coverRun26016 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26048 : a<26048
        ·
          exact List.all_eq_true.mp coverRun26032 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26080 : a<26080
      ·
        exact List.all_eq_true.mp coverRun26064 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26096 : a<26096
        ·
          exact List.all_eq_true.mp coverRun26080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
