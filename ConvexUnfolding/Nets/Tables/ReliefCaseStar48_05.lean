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
theorem coverRun26370 : (List.range' 26370 16).all checkCoverage=true := indexed_coverage_range 26370 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26386 : (List.range' 26386 16).all checkCoverage=true := indexed_coverage_range 26386 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26402 : (List.range' 26402 16).all checkCoverage=true := indexed_coverage_range 26402 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26418 : (List.range' 26418 16).all checkCoverage=true := indexed_coverage_range 26418 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26434 : (List.range' 26434 16).all checkCoverage=true := indexed_coverage_range 26434 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26450 : (List.range' 26450 10).all checkCoverage=true := indexed_coverage_range 26450 10 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar48_5 (a : Nat) (lo : 26370≤a) (hi : a<26460) : checkCoverage a=true := by
  by_cases s26418 : a<26418
  ·
    by_cases s26386 : a<26386
    ·
      exact List.all_eq_true.mp coverRun26370 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26402 : a<26402
      ·
        exact List.all_eq_true.mp coverRun26386 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26402 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26434 : a<26434
    ·
      exact List.all_eq_true.mp coverRun26418 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26450 : a<26450
      ·
        exact List.all_eq_true.mp coverRun26434 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun26450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
