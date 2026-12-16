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
theorem coverRun25020 : (List.range' 25020 16).all checkCoverage=true := indexed_coverage_range 25020 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25036 : (List.range' 25036 16).all checkCoverage=true := indexed_coverage_range 25036 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25052 : (List.range' 25052 16).all checkCoverage=true := indexed_coverage_range 25052 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25068 : (List.range' 25068 16).all checkCoverage=true := indexed_coverage_range 25068 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25084 : (List.range' 25084 16).all checkCoverage=true := indexed_coverage_range 25084 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25100 : (List.range' 25100 16).all checkCoverage=true := indexed_coverage_range 25100 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25116 : (List.range' 25116 16).all checkCoverage=true := indexed_coverage_range 25116 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25132 : (List.range' 25132 16).all checkCoverage=true := indexed_coverage_range 25132 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25148 : (List.range' 25148 16).all checkCoverage=true := indexed_coverage_range 25148 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25164 : (List.range' 25164 16).all checkCoverage=true := indexed_coverage_range 25164 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25180 : (List.range' 25180 16).all checkCoverage=true := indexed_coverage_range 25180 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun25196 : (List.range' 25196 4).all checkCoverage=true := indexed_coverage_range 25196 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar46_1 (a : Nat) (lo : 25020≤a) (hi : a<25200) : checkCoverage a=true := by
  by_cases s25116 : a<25116
  ·
    by_cases s25068 : a<25068
    ·
      by_cases s25036 : a<25036
      ·
        exact List.all_eq_true.mp coverRun25020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25052 : a<25052
        ·
          exact List.all_eq_true.mp coverRun25036 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25084 : a<25084
      ·
        exact List.all_eq_true.mp coverRun25068 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25100 : a<25100
        ·
          exact List.all_eq_true.mp coverRun25084 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s25164 : a<25164
    ·
      by_cases s25132 : a<25132
      ·
        exact List.all_eq_true.mp coverRun25116 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25148 : a<25148
        ·
          exact List.all_eq_true.mp coverRun25132 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25148 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25180 : a<25180
      ·
        exact List.all_eq_true.mp coverRun25164 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25196 : a<25196
        ·
          exact List.all_eq_true.mp coverRun25180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun25196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
