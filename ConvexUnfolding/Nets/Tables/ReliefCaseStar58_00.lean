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
theorem coverRun31320 : (List.range' 31320 16).all checkCoverage=true := indexed_coverage_range 31320 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31336 : (List.range' 31336 16).all checkCoverage=true := indexed_coverage_range 31336 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31352 : (List.range' 31352 16).all checkCoverage=true := indexed_coverage_range 31352 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31368 : (List.range' 31368 16).all checkCoverage=true := indexed_coverage_range 31368 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31384 : (List.range' 31384 16).all checkCoverage=true := indexed_coverage_range 31384 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31400 : (List.range' 31400 16).all checkCoverage=true := indexed_coverage_range 31400 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31416 : (List.range' 31416 16).all checkCoverage=true := indexed_coverage_range 31416 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31432 : (List.range' 31432 16).all checkCoverage=true := indexed_coverage_range 31432 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31448 : (List.range' 31448 16).all checkCoverage=true := indexed_coverage_range 31448 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31464 : (List.range' 31464 16).all checkCoverage=true := indexed_coverage_range 31464 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31480 : (List.range' 31480 16).all checkCoverage=true := indexed_coverage_range 31480 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31496 : (List.range' 31496 4).all checkCoverage=true := indexed_coverage_range 31496 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar58_0 (a : Nat) (lo : 31320≤a) (hi : a<31500) : checkCoverage a=true := by
  by_cases s31416 : a<31416
  ·
    by_cases s31368 : a<31368
    ·
      by_cases s31336 : a<31336
      ·
        exact List.all_eq_true.mp coverRun31320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31352 : a<31352
        ·
          exact List.all_eq_true.mp coverRun31336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31384 : a<31384
      ·
        exact List.all_eq_true.mp coverRun31368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31400 : a<31400
        ·
          exact List.all_eq_true.mp coverRun31384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31464 : a<31464
    ·
      by_cases s31432 : a<31432
      ·
        exact List.all_eq_true.mp coverRun31416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31448 : a<31448
        ·
          exact List.all_eq_true.mp coverRun31432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31448 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31480 : a<31480
      ·
        exact List.all_eq_true.mp coverRun31464 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31496 : a<31496
        ·
          exact List.all_eq_true.mp coverRun31480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31496 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
