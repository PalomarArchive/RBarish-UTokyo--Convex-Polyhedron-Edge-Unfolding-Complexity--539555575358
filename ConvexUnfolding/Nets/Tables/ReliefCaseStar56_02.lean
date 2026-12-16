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
theorem coverRun30516 : (List.range' 30516 16).all checkCoverage=true := indexed_coverage_range 30516 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30532 : (List.range' 30532 16).all checkCoverage=true := indexed_coverage_range 30532 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30548 : (List.range' 30548 16).all checkCoverage=true := indexed_coverage_range 30548 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30564 : (List.range' 30564 16).all checkCoverage=true := indexed_coverage_range 30564 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30580 : (List.range' 30580 16).all checkCoverage=true := indexed_coverage_range 30580 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30596 : (List.range' 30596 16).all checkCoverage=true := indexed_coverage_range 30596 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30612 : (List.range' 30612 16).all checkCoverage=true := indexed_coverage_range 30612 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30628 : (List.range' 30628 16).all checkCoverage=true := indexed_coverage_range 30628 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30644 : (List.range' 30644 16).all checkCoverage=true := indexed_coverage_range 30644 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30660 : (List.range' 30660 16).all checkCoverage=true := indexed_coverage_range 30660 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30676 : (List.range' 30676 16).all checkCoverage=true := indexed_coverage_range 30676 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun30692 : (List.range' 30692 4).all checkCoverage=true := indexed_coverage_range 30692 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar56_2 (a : Nat) (lo : 30516≤a) (hi : a<30696) : checkCoverage a=true := by
  by_cases s30612 : a<30612
  ·
    by_cases s30564 : a<30564
    ·
      by_cases s30532 : a<30532
      ·
        exact List.all_eq_true.mp coverRun30516 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30548 : a<30548
        ·
          exact List.all_eq_true.mp coverRun30532 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30580 : a<30580
      ·
        exact List.all_eq_true.mp coverRun30564 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30596 : a<30596
        ·
          exact List.all_eq_true.mp coverRun30580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30660 : a<30660
    ·
      by_cases s30628 : a<30628
      ·
        exact List.all_eq_true.mp coverRun30612 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30644 : a<30644
        ·
          exact List.all_eq_true.mp coverRun30628 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30676 : a<30676
      ·
        exact List.all_eq_true.mp coverRun30660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30692 : a<30692
        ·
          exact List.all_eq_true.mp coverRun30676 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun30692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
