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
theorem coverRun8595 : (List.range' 8595 16).all checkCoverage=true := indexed_coverage_range 8595 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8611 : (List.range' 8611 16).all checkCoverage=true := indexed_coverage_range 8611 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8627 : (List.range' 8627 13).all checkCoverage=true := indexed_coverage_range 8627 13 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar15_8 (a : Nat) (lo : 8595≤a) (hi : a<8640) : checkCoverage a=true := by
  by_cases s8611 : a<8611
  ·
    exact List.all_eq_true.mp coverRun8595 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8627 : a<8627
    ·
      exact List.all_eq_true.mp coverRun8611 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun8627 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
