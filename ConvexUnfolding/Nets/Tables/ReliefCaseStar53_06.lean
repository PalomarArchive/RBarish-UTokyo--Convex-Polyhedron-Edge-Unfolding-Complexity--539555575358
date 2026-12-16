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
theorem coverRun29106 : (List.range' 29106 16).all checkCoverage=true := indexed_coverage_range 29106 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun29122 : (List.range' 29122 16).all checkCoverage=true := indexed_coverage_range 29122 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun29138 : (List.range' 29138 16).all checkCoverage=true := indexed_coverage_range 29138 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun29154 : (List.range' 29154 6).all checkCoverage=true := indexed_coverage_range 29154 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar53_6 (a : Nat) (lo : 29106≤a) (hi : a<29160) : checkCoverage a=true := by
  by_cases s29138 : a<29138
  ·
    by_cases s29122 : a<29122
    ·
      exact List.all_eq_true.mp coverRun29106 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun29122 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s29154 : a<29154
    ·
      exact List.all_eq_true.mp coverRun29138 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun29154 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
