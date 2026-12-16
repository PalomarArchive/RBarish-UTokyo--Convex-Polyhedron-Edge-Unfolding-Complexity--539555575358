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
theorem coverRun7560 : (List.range' 7560 16).all checkCoverage=true := indexed_coverage_range 7560 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7576 : (List.range' 7576 16).all checkCoverage=true := indexed_coverage_range 7576 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7592 : (List.range' 7592 16).all checkCoverage=true := indexed_coverage_range 7592 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7608 : (List.range' 7608 16).all checkCoverage=true := indexed_coverage_range 7608 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7624 : (List.range' 7624 16).all checkCoverage=true := indexed_coverage_range 7624 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7640 : (List.range' 7640 16).all checkCoverage=true := indexed_coverage_range 7640 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7656 : (List.range' 7656 16).all checkCoverage=true := indexed_coverage_range 7656 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7672 : (List.range' 7672 16).all checkCoverage=true := indexed_coverage_range 7672 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7688 : (List.range' 7688 16).all checkCoverage=true := indexed_coverage_range 7688 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7704 : (List.range' 7704 16).all checkCoverage=true := indexed_coverage_range 7704 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7720 : (List.range' 7720 16).all checkCoverage=true := indexed_coverage_range 7720 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun7736 : (List.range' 7736 4).all checkCoverage=true := indexed_coverage_range 7736 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar14_0 (a : Nat) (lo : 7560≤a) (hi : a<7740) : checkCoverage a=true := by
  by_cases s7656 : a<7656
  ·
    by_cases s7608 : a<7608
    ·
      by_cases s7576 : a<7576
      ·
        exact List.all_eq_true.mp coverRun7560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7592 : a<7592
        ·
          exact List.all_eq_true.mp coverRun7576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7624 : a<7624
      ·
        exact List.all_eq_true.mp coverRun7608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7640 : a<7640
        ·
          exact List.all_eq_true.mp coverRun7624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7704 : a<7704
    ·
      by_cases s7672 : a<7672
      ·
        exact List.all_eq_true.mp coverRun7656 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7688 : a<7688
        ·
          exact List.all_eq_true.mp coverRun7672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7688 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7720 : a<7720
      ·
        exact List.all_eq_true.mp coverRun7704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7736 : a<7736
        ·
          exact List.all_eq_true.mp coverRun7720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun7736 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
