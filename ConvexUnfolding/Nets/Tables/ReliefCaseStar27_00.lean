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
theorem coverRun14580 : (List.range' 14580 16).all checkCoverage=true := indexed_coverage_range 14580 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14596 : (List.range' 14596 16).all checkCoverage=true := indexed_coverage_range 14596 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14612 : (List.range' 14612 16).all checkCoverage=true := indexed_coverage_range 14612 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14628 : (List.range' 14628 16).all checkCoverage=true := indexed_coverage_range 14628 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14644 : (List.range' 14644 16).all checkCoverage=true := indexed_coverage_range 14644 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14660 : (List.range' 14660 16).all checkCoverage=true := indexed_coverage_range 14660 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14676 : (List.range' 14676 16).all checkCoverage=true := indexed_coverage_range 14676 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14692 : (List.range' 14692 16).all checkCoverage=true := indexed_coverage_range 14692 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14708 : (List.range' 14708 16).all checkCoverage=true := indexed_coverage_range 14708 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14724 : (List.range' 14724 16).all checkCoverage=true := indexed_coverage_range 14724 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14740 : (List.range' 14740 16).all checkCoverage=true := indexed_coverage_range 14740 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14756 : (List.range' 14756 4).all checkCoverage=true := indexed_coverage_range 14756 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar27_0 (a : Nat) (lo : 14580≤a) (hi : a<14760) : checkCoverage a=true := by
  by_cases s14676 : a<14676
  ·
    by_cases s14628 : a<14628
    ·
      by_cases s14596 : a<14596
      ·
        exact List.all_eq_true.mp coverRun14580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14612 : a<14612
        ·
          exact List.all_eq_true.mp coverRun14596 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14612 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14644 : a<14644
      ·
        exact List.all_eq_true.mp coverRun14628 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14660 : a<14660
        ·
          exact List.all_eq_true.mp coverRun14644 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14724 : a<14724
    ·
      by_cases s14692 : a<14692
      ·
        exact List.all_eq_true.mp coverRun14676 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14708 : a<14708
        ·
          exact List.all_eq_true.mp coverRun14692 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14708 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14740 : a<14740
      ·
        exact List.all_eq_true.mp coverRun14724 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14756 : a<14756
        ·
          exact List.all_eq_true.mp coverRun14740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun14756 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
