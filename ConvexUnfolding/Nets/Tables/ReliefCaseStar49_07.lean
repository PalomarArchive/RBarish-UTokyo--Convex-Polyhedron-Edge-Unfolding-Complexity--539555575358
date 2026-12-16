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
theorem coverRun26823 : (List.range' 26823 16).all checkCoverage=true := indexed_coverage_range 26823 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26839 : (List.range' 26839 16).all checkCoverage=true := indexed_coverage_range 26839 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26855 : (List.range' 26855 16).all checkCoverage=true := indexed_coverage_range 26855 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26871 : (List.range' 26871 16).all checkCoverage=true := indexed_coverage_range 26871 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26887 : (List.range' 26887 16).all checkCoverage=true := indexed_coverage_range 26887 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26903 : (List.range' 26903 16).all checkCoverage=true := indexed_coverage_range 26903 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26919 : (List.range' 26919 16).all checkCoverage=true := indexed_coverage_range 26919 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26935 : (List.range' 26935 16).all checkCoverage=true := indexed_coverage_range 26935 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26951 : (List.range' 26951 16).all checkCoverage=true := indexed_coverage_range 26951 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26967 : (List.range' 26967 16).all checkCoverage=true := indexed_coverage_range 26967 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26983 : (List.range' 26983 16).all checkCoverage=true := indexed_coverage_range 26983 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26999 : (List.range' 26999 1).all checkCoverage=true := indexed_coverage_range 26999 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar49_7 (a : Nat) (lo : 26823≤a) (hi : a<27000) : checkCoverage a=true := by
  by_cases s26919 : a<26919
  ·
    by_cases s26871 : a<26871
    ·
      by_cases s26839 : a<26839
      ·
        exact List.all_eq_true.mp coverRun26823 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26855 : a<26855
        ·
          exact List.all_eq_true.mp coverRun26839 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26855 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26887 : a<26887
      ·
        exact List.all_eq_true.mp coverRun26871 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26903 : a<26903
        ·
          exact List.all_eq_true.mp coverRun26887 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26903 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26967 : a<26967
    ·
      by_cases s26935 : a<26935
      ·
        exact List.all_eq_true.mp coverRun26919 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26951 : a<26951
        ·
          exact List.all_eq_true.mp coverRun26935 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26951 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26983 : a<26983
      ·
        exact List.all_eq_true.mp coverRun26967 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26999 : a<26999
        ·
          exact List.all_eq_true.mp coverRun26983 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26999 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
