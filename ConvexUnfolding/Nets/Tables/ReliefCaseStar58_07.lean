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
theorem coverRun31794 : (List.range' 31794 16).all checkCoverage=true := indexed_coverage_range 31794 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31810 : (List.range' 31810 16).all checkCoverage=true := indexed_coverage_range 31810 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31826 : (List.range' 31826 16).all checkCoverage=true := indexed_coverage_range 31826 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31842 : (List.range' 31842 16).all checkCoverage=true := indexed_coverage_range 31842 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31858 : (List.range' 31858 2).all checkCoverage=true := indexed_coverage_range 31858 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar58_7 (a : Nat) (lo : 31794≤a) (hi : a<31860) : checkCoverage a=true := by
  by_cases s31826 : a<31826
  ·
    by_cases s31810 : a<31810
    ·
      exact List.all_eq_true.mp coverRun31794 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun31810 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31842 : a<31842
    ·
      exact List.all_eq_true.mp coverRun31826 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31858 : a<31858
      ·
        exact List.all_eq_true.mp coverRun31842 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31858 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
