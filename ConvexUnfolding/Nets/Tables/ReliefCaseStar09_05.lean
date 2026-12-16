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
theorem coverRun5259 : (List.range' 5259 16).all checkCoverage=true := indexed_coverage_range 5259 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5275 : (List.range' 5275 16).all checkCoverage=true := indexed_coverage_range 5275 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5291 : (List.range' 5291 16).all checkCoverage=true := indexed_coverage_range 5291 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5307 : (List.range' 5307 16).all checkCoverage=true := indexed_coverage_range 5307 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5323 : (List.range' 5323 16).all checkCoverage=true := indexed_coverage_range 5323 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5339 : (List.range' 5339 16).all checkCoverage=true := indexed_coverage_range 5339 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5355 : (List.range' 5355 16).all checkCoverage=true := indexed_coverage_range 5355 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5371 : (List.range' 5371 16).all checkCoverage=true := indexed_coverage_range 5371 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5387 : (List.range' 5387 13).all checkCoverage=true := indexed_coverage_range 5387 13 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar9_5 (a : Nat) (lo : 5259≤a) (hi : a<5400) : checkCoverage a=true := by
  by_cases s5323 : a<5323
  ·
    by_cases s5291 : a<5291
    ·
      by_cases s5275 : a<5275
      ·
        exact List.all_eq_true.mp coverRun5259 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5275 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5307 : a<5307
      ·
        exact List.all_eq_true.mp coverRun5291 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5307 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5355 : a<5355
    ·
      by_cases s5339 : a<5339
      ·
        exact List.all_eq_true.mp coverRun5323 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5339 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5371 : a<5371
      ·
        exact List.all_eq_true.mp coverRun5355 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5387 : a<5387
        ·
          exact List.all_eq_true.mp coverRun5371 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5387 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
