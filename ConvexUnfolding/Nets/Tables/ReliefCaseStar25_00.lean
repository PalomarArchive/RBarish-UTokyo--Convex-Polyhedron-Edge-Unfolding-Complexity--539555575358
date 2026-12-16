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
theorem coverRun13500 : (List.range' 13500 16).all checkCoverage=true := indexed_coverage_range 13500 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13516 : (List.range' 13516 16).all checkCoverage=true := indexed_coverage_range 13516 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13532 : (List.range' 13532 16).all checkCoverage=true := indexed_coverage_range 13532 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13548 : (List.range' 13548 16).all checkCoverage=true := indexed_coverage_range 13548 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13564 : (List.range' 13564 16).all checkCoverage=true := indexed_coverage_range 13564 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13580 : (List.range' 13580 16).all checkCoverage=true := indexed_coverage_range 13580 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13596 : (List.range' 13596 16).all checkCoverage=true := indexed_coverage_range 13596 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13612 : (List.range' 13612 16).all checkCoverage=true := indexed_coverage_range 13612 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13628 : (List.range' 13628 16).all checkCoverage=true := indexed_coverage_range 13628 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13644 : (List.range' 13644 16).all checkCoverage=true := indexed_coverage_range 13644 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13660 : (List.range' 13660 16).all checkCoverage=true := indexed_coverage_range 13660 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13676 : (List.range' 13676 4).all checkCoverage=true := indexed_coverage_range 13676 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar25_0 (a : Nat) (lo : 13500≤a) (hi : a<13680) : checkCoverage a=true := by
  by_cases s13596 : a<13596
  ·
    by_cases s13548 : a<13548
    ·
      by_cases s13516 : a<13516
      ·
        exact List.all_eq_true.mp coverRun13500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13532 : a<13532
        ·
          exact List.all_eq_true.mp coverRun13516 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13532 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13564 : a<13564
      ·
        exact List.all_eq_true.mp coverRun13548 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13580 : a<13580
        ·
          exact List.all_eq_true.mp coverRun13564 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13644 : a<13644
    ·
      by_cases s13612 : a<13612
      ·
        exact List.all_eq_true.mp coverRun13596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13628 : a<13628
        ·
          exact List.all_eq_true.mp coverRun13612 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13628 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13660 : a<13660
      ·
        exact List.all_eq_true.mp coverRun13644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13676 : a<13676
        ·
          exact List.all_eq_true.mp coverRun13660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun13676 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
