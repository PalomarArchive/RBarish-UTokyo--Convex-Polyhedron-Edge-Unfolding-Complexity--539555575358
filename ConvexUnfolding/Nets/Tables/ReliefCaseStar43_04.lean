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
theorem coverRun23703 : (List.range' 23703 16).all checkCoverage=true := indexed_coverage_range 23703 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23719 : (List.range' 23719 16).all checkCoverage=true := indexed_coverage_range 23719 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23735 : (List.range' 23735 16).all checkCoverage=true := indexed_coverage_range 23735 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun23751 : (List.range' 23751 9).all checkCoverage=true := indexed_coverage_range 23751 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar43_4 (a : Nat) (lo : 23703≤a) (hi : a<23760) : checkCoverage a=true := by
  by_cases s23735 : a<23735
  ·
    by_cases s23719 : a<23719
    ·
      exact List.all_eq_true.mp coverRun23703 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun23719 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s23751 : a<23751
    ·
      exact List.all_eq_true.mp coverRun23735 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun23751 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
