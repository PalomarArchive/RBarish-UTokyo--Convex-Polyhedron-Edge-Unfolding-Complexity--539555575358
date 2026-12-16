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
theorem coverRun2700 : (List.range' 2700 16).all checkCoverage=true := indexed_coverage_range 2700 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2716 : (List.range' 2716 16).all checkCoverage=true := indexed_coverage_range 2716 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2732 : (List.range' 2732 16).all checkCoverage=true := indexed_coverage_range 2732 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2748 : (List.range' 2748 16).all checkCoverage=true := indexed_coverage_range 2748 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2764 : (List.range' 2764 16).all checkCoverage=true := indexed_coverage_range 2764 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2780 : (List.range' 2780 16).all checkCoverage=true := indexed_coverage_range 2780 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2796 : (List.range' 2796 16).all checkCoverage=true := indexed_coverage_range 2796 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2812 : (List.range' 2812 16).all checkCoverage=true := indexed_coverage_range 2812 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2828 : (List.range' 2828 16).all checkCoverage=true := indexed_coverage_range 2828 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2844 : (List.range' 2844 16).all checkCoverage=true := indexed_coverage_range 2844 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2860 : (List.range' 2860 16).all checkCoverage=true := indexed_coverage_range 2860 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2876 : (List.range' 2876 4).all checkCoverage=true := indexed_coverage_range 2876 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar5_0 (a : Nat) (lo : 2700≤a) (hi : a<2880) : checkCoverage a=true := by
  by_cases s2796 : a<2796
  ·
    by_cases s2748 : a<2748
    ·
      by_cases s2716 : a<2716
      ·
        exact List.all_eq_true.mp coverRun2700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2732 : a<2732
        ·
          exact List.all_eq_true.mp coverRun2716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2732 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2764 : a<2764
      ·
        exact List.all_eq_true.mp coverRun2748 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2780 : a<2780
        ·
          exact List.all_eq_true.mp coverRun2764 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2844 : a<2844
    ·
      by_cases s2812 : a<2812
      ·
        exact List.all_eq_true.mp coverRun2796 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2828 : a<2828
        ·
          exact List.all_eq_true.mp coverRun2812 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2828 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2860 : a<2860
      ·
        exact List.all_eq_true.mp coverRun2844 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2876 : a<2876
        ·
          exact List.all_eq_true.mp coverRun2860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2876 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
