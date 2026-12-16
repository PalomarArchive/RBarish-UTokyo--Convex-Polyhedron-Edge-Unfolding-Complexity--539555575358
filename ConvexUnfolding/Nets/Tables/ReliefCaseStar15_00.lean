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
theorem coverRun8100 : (List.range' 8100 16).all checkCoverage=true := indexed_coverage_range 8100 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8116 : (List.range' 8116 16).all checkCoverage=true := indexed_coverage_range 8116 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8132 : (List.range' 8132 16).all checkCoverage=true := indexed_coverage_range 8132 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8148 : (List.range' 8148 16).all checkCoverage=true := indexed_coverage_range 8148 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8164 : (List.range' 8164 16).all checkCoverage=true := indexed_coverage_range 8164 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8180 : (List.range' 8180 16).all checkCoverage=true := indexed_coverage_range 8180 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8196 : (List.range' 8196 16).all checkCoverage=true := indexed_coverage_range 8196 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8212 : (List.range' 8212 16).all checkCoverage=true := indexed_coverage_range 8212 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8228 : (List.range' 8228 16).all checkCoverage=true := indexed_coverage_range 8228 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8244 : (List.range' 8244 16).all checkCoverage=true := indexed_coverage_range 8244 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8260 : (List.range' 8260 16).all checkCoverage=true := indexed_coverage_range 8260 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun8276 : (List.range' 8276 4).all checkCoverage=true := indexed_coverage_range 8276 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar15_0 (a : Nat) (lo : 8100≤a) (hi : a<8280) : checkCoverage a=true := by
  by_cases s8196 : a<8196
  ·
    by_cases s8148 : a<8148
    ·
      by_cases s8116 : a<8116
      ·
        exact List.all_eq_true.mp coverRun8100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8132 : a<8132
        ·
          exact List.all_eq_true.mp coverRun8116 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8132 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8164 : a<8164
      ·
        exact List.all_eq_true.mp coverRun8148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8180 : a<8180
        ·
          exact List.all_eq_true.mp coverRun8164 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8244 : a<8244
    ·
      by_cases s8212 : a<8212
      ·
        exact List.all_eq_true.mp coverRun8196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8228 : a<8228
        ·
          exact List.all_eq_true.mp coverRun8212 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8228 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8260 : a<8260
      ·
        exact List.all_eq_true.mp coverRun8244 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8276 : a<8276
        ·
          exact List.all_eq_true.mp coverRun8260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun8276 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
