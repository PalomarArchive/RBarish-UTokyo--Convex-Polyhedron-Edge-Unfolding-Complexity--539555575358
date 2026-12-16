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
theorem coverRun18360 : (List.range' 18360 16).all checkCoverage=true := indexed_coverage_range 18360 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18376 : (List.range' 18376 16).all checkCoverage=true := indexed_coverage_range 18376 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18392 : (List.range' 18392 16).all checkCoverage=true := indexed_coverage_range 18392 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18408 : (List.range' 18408 16).all checkCoverage=true := indexed_coverage_range 18408 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18424 : (List.range' 18424 16).all checkCoverage=true := indexed_coverage_range 18424 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18440 : (List.range' 18440 16).all checkCoverage=true := indexed_coverage_range 18440 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18456 : (List.range' 18456 16).all checkCoverage=true := indexed_coverage_range 18456 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18472 : (List.range' 18472 16).all checkCoverage=true := indexed_coverage_range 18472 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18488 : (List.range' 18488 16).all checkCoverage=true := indexed_coverage_range 18488 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18504 : (List.range' 18504 16).all checkCoverage=true := indexed_coverage_range 18504 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18520 : (List.range' 18520 16).all checkCoverage=true := indexed_coverage_range 18520 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun18536 : (List.range' 18536 4).all checkCoverage=true := indexed_coverage_range 18536 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar34_0 (a : Nat) (lo : 18360≤a) (hi : a<18540) : checkCoverage a=true := by
  by_cases s18456 : a<18456
  ·
    by_cases s18408 : a<18408
    ·
      by_cases s18376 : a<18376
      ·
        exact List.all_eq_true.mp coverRun18360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18392 : a<18392
        ·
          exact List.all_eq_true.mp coverRun18376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18424 : a<18424
      ·
        exact List.all_eq_true.mp coverRun18408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18440 : a<18440
        ·
          exact List.all_eq_true.mp coverRun18424 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s18504 : a<18504
    ·
      by_cases s18472 : a<18472
      ·
        exact List.all_eq_true.mp coverRun18456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18488 : a<18488
        ·
          exact List.all_eq_true.mp coverRun18472 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18488 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18520 : a<18520
      ·
        exact List.all_eq_true.mp coverRun18504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18536 : a<18536
        ·
          exact List.all_eq_true.mp coverRun18520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun18536 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
