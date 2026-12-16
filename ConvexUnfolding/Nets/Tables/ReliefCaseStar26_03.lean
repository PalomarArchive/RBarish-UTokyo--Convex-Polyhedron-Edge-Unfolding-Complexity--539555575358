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
theorem coverRun14388 : (List.range' 14388 16).all checkCoverage=true := indexed_coverage_range 14388 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14404 : (List.range' 14404 16).all checkCoverage=true := indexed_coverage_range 14404 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14420 : (List.range' 14420 16).all checkCoverage=true := indexed_coverage_range 14420 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14436 : (List.range' 14436 16).all checkCoverage=true := indexed_coverage_range 14436 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14452 : (List.range' 14452 16).all checkCoverage=true := indexed_coverage_range 14452 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14468 : (List.range' 14468 16).all checkCoverage=true := indexed_coverage_range 14468 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14484 : (List.range' 14484 16).all checkCoverage=true := indexed_coverage_range 14484 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14500 : (List.range' 14500 16).all checkCoverage=true := indexed_coverage_range 14500 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14516 : (List.range' 14516 16).all checkCoverage=true := indexed_coverage_range 14516 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14532 : (List.range' 14532 16).all checkCoverage=true := indexed_coverage_range 14532 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14548 : (List.range' 14548 16).all checkCoverage=true := indexed_coverage_range 14548 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14564 : (List.range' 14564 4).all checkCoverage=true := indexed_coverage_range 14564 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar26_3 (a : Nat) (lo : 14388≤a) (hi : a<14568) : checkCoverage a=true := by
  by_cases s14484 : a<14484
  ·
    by_cases s14436 : a<14436
    ·
      by_cases s14404 : a<14404
      ·
        exact List.all_eq_true.mp coverRun14388 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14420 : a<14420
        ·
          exact List.all_eq_true.mp coverRun14404 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14452 : a<14452
      ·
        exact List.all_eq_true.mp coverRun14436 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14468 : a<14468
        ·
          exact List.all_eq_true.mp coverRun14452 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14468 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14532 : a<14532
    ·
      by_cases s14500 : a<14500
      ·
        exact List.all_eq_true.mp coverRun14484 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14516 : a<14516
        ·
          exact List.all_eq_true.mp coverRun14500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14516 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14548 : a<14548
      ·
        exact List.all_eq_true.mp coverRun14532 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14564 : a<14564
        ·
          exact List.all_eq_true.mp coverRun14548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14564 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
