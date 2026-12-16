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
theorem coverRun31164 : (List.range' 31164 16).all checkCoverage=true := indexed_coverage_range 31164 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31180 : (List.range' 31180 16).all checkCoverage=true := indexed_coverage_range 31180 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31196 : (List.range' 31196 16).all checkCoverage=true := indexed_coverage_range 31196 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31212 : (List.range' 31212 16).all checkCoverage=true := indexed_coverage_range 31212 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31228 : (List.range' 31228 16).all checkCoverage=true := indexed_coverage_range 31228 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31244 : (List.range' 31244 16).all checkCoverage=true := indexed_coverage_range 31244 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31260 : (List.range' 31260 16).all checkCoverage=true := indexed_coverage_range 31260 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31276 : (List.range' 31276 16).all checkCoverage=true := indexed_coverage_range 31276 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31292 : (List.range' 31292 16).all checkCoverage=true := indexed_coverage_range 31292 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31308 : (List.range' 31308 12).all checkCoverage=true := indexed_coverage_range 31308 12 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar57_4 (a : Nat) (lo : 31164≤a) (hi : a<31320) : checkCoverage a=true := by
  by_cases s31244 : a<31244
  ·
    by_cases s31196 : a<31196
    ·
      by_cases s31180 : a<31180
      ·
        exact List.all_eq_true.mp coverRun31164 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31212 : a<31212
      ·
        exact List.all_eq_true.mp coverRun31196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31228 : a<31228
        ·
          exact List.all_eq_true.mp coverRun31212 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31228 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31276 : a<31276
    ·
      by_cases s31260 : a<31260
      ·
        exact List.all_eq_true.mp coverRun31244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31292 : a<31292
      ·
        exact List.all_eq_true.mp coverRun31276 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31308 : a<31308
        ·
          exact List.all_eq_true.mp coverRun31292 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31308 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
