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
theorem coverRun13941 : (List.range' 13941 16).all checkCoverage=true := indexed_coverage_range 13941 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13957 : (List.range' 13957 16).all checkCoverage=true := indexed_coverage_range 13957 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13973 : (List.range' 13973 16).all checkCoverage=true := indexed_coverage_range 13973 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun13989 : (List.range' 13989 16).all checkCoverage=true := indexed_coverage_range 13989 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14005 : (List.range' 14005 16).all checkCoverage=true := indexed_coverage_range 14005 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14021 : (List.range' 14021 16).all checkCoverage=true := indexed_coverage_range 14021 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun14037 : (List.range' 14037 3).all checkCoverage=true := indexed_coverage_range 14037 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar25_4 (a : Nat) (lo : 13941≤a) (hi : a<14040) : checkCoverage a=true := by
  by_cases s13989 : a<13989
  ·
    by_cases s13957 : a<13957
    ·
      exact List.all_eq_true.mp coverRun13941 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13973 : a<13973
      ·
        exact List.all_eq_true.mp coverRun13957 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun13973 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s14021 : a<14021
    ·
      by_cases s14005 : a<14005
      ·
        exact List.all_eq_true.mp coverRun13989 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun14005 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14037 : a<14037
      ·
        exact List.all_eq_true.mp coverRun14021 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun14037 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
