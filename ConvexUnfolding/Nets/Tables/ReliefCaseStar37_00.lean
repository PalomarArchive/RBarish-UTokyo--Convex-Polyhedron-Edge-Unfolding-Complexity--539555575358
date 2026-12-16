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
theorem coverRun19980 : (List.range' 19980 16).all checkCoverage=true := indexed_coverage_range 19980 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun19996 : (List.range' 19996 16).all checkCoverage=true := indexed_coverage_range 19996 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20012 : (List.range' 20012 16).all checkCoverage=true := indexed_coverage_range 20012 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20028 : (List.range' 20028 16).all checkCoverage=true := indexed_coverage_range 20028 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20044 : (List.range' 20044 16).all checkCoverage=true := indexed_coverage_range 20044 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20060 : (List.range' 20060 16).all checkCoverage=true := indexed_coverage_range 20060 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20076 : (List.range' 20076 16).all checkCoverage=true := indexed_coverage_range 20076 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20092 : (List.range' 20092 16).all checkCoverage=true := indexed_coverage_range 20092 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20108 : (List.range' 20108 16).all checkCoverage=true := indexed_coverage_range 20108 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20124 : (List.range' 20124 16).all checkCoverage=true := indexed_coverage_range 20124 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20140 : (List.range' 20140 16).all checkCoverage=true := indexed_coverage_range 20140 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun20156 : (List.range' 20156 4).all checkCoverage=true := indexed_coverage_range 20156 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar37_0 (a : Nat) (lo : 19980≤a) (hi : a<20160) : checkCoverage a=true := by
  by_cases s20076 : a<20076
  ·
    by_cases s20028 : a<20028
    ·
      by_cases s19996 : a<19996
      ·
        exact List.all_eq_true.mp coverRun19980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20012 : a<20012
        ·
          exact List.all_eq_true.mp coverRun19996 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20012 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20044 : a<20044
      ·
        exact List.all_eq_true.mp coverRun20028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20060 : a<20060
        ·
          exact List.all_eq_true.mp coverRun20044 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s20124 : a<20124
    ·
      by_cases s20092 : a<20092
      ·
        exact List.all_eq_true.mp coverRun20076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20108 : a<20108
        ·
          exact List.all_eq_true.mp coverRun20092 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20108 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20140 : a<20140
      ·
        exact List.all_eq_true.mp coverRun20124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20156 : a<20156
        ·
          exact List.all_eq_true.mp coverRun20140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun20156 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
