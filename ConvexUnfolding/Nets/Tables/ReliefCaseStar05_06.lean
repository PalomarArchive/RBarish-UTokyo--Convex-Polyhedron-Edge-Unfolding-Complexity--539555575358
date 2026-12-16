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
theorem coverRun3207 : (List.range' 3207 16).all checkCoverage=true := indexed_coverage_range 3207 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3223 : (List.range' 3223 16).all checkCoverage=true := indexed_coverage_range 3223 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3239 : (List.range' 3239 1).all checkCoverage=true := indexed_coverage_range 3239 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar5_6 (a : Nat) (lo : 3207≤a) (hi : a<3240) : checkCoverage a=true := by
  by_cases s3223 : a<3223
  ·
    exact List.all_eq_true.mp coverRun3207 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3239 : a<3239
    ·
      exact List.all_eq_true.mp coverRun3223 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun3239 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
