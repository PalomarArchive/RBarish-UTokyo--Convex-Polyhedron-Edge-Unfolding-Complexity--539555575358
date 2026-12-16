module
public import ConvexUnfolding.Nets.Tables.ReliefLookupPair
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners
public import ConvexUnfolding.Nets.Tables.ReliefCoverageNeighbor
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
private theorem partners28746_6467 : (List.range' 6467 5).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6472 : (List.range' 6472 5).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6477 : (List.range' 6477 5).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6482 : (List.range' 6482 5).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6487 : (List.range' 6487 5).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6492 : (List.range' 6492 5).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6497 : (List.range' 6497 7).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6504 : (List.range' 6504 10).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6514 : (List.range' 6514 10).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6524 : (List.range' 6524 10).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6534 : (List.range' 6534 10).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6544 : (List.range' 6544 10).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6554 : (List.range' 6554 10).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28746_6564 : (List.range' 6564 6).all (neighborCheck 28746)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28746 : (List.range' 28746 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28746 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28746_6467
        (checked_append 6472 5 5 partners28746_6472 partners28746_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28746_6482 partners28746_6487)
        (checked_append 6492 5 7 partners28746_6492 partners28746_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28746_6504
        (checked_append 6514 10 10 partners28746_6514 partners28746_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28746_6534 partners28746_6544)
        (checked_append 6554 10 6 partners28746_6554 partners28746_6564)))))

theorem coverRun28746 : (List.range' 28746 1).all checkCoverage=true :=
  cornerCoverage28746
set_option maxRecDepth 20000 in
theorem coverRun28747 : (List.range' 28747 16).all checkCoverage=true := indexed_coverage_range 28747 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28763 : (List.range' 28763 16).all checkCoverage=true := indexed_coverage_range 28763 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28779 : (List.range' 28779 16).all checkCoverage=true := indexed_coverage_range 28779 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28795 : (List.range' 28795 16).all checkCoverage=true := indexed_coverage_range 28795 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28811 : (List.range' 28811 16).all checkCoverage=true := indexed_coverage_range 28811 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28827 : (List.range' 28827 16).all checkCoverage=true := indexed_coverage_range 28827 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28843 : (List.range' 28843 16).all checkCoverage=true := indexed_coverage_range 28843 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28859 : (List.range' 28859 16).all checkCoverage=true := indexed_coverage_range 28859 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28875 : (List.range' 28875 16).all checkCoverage=true := indexed_coverage_range 28875 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28891 : (List.range' 28891 16).all checkCoverage=true := indexed_coverage_range 28891 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28907 : (List.range' 28907 16).all checkCoverage=true := indexed_coverage_range 28907 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28923 : (List.range' 28923 3).all checkCoverage=true := indexed_coverage_range 28923 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar53_4 (a : Nat) (lo : 28746≤a) (hi : a<28926) : checkCoverage a=true := by
  by_cases s28827 : a<28827
  ·
    by_cases s28779 : a<28779
    ·
      by_cases s28747 : a<28747
      ·
        exact List.all_eq_true.mp coverRun28746 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28763 : a<28763
        ·
          exact List.all_eq_true.mp coverRun28747 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28763 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28795 : a<28795
      ·
        exact List.all_eq_true.mp coverRun28779 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28811 : a<28811
        ·
          exact List.all_eq_true.mp coverRun28795 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28811 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s28875 : a<28875
    ·
      by_cases s28843 : a<28843
      ·
        exact List.all_eq_true.mp coverRun28827 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28859 : a<28859
        ·
          exact List.all_eq_true.mp coverRun28843 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28859 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28907 : a<28907
      ·
        by_cases s28891 : a<28891
        ·
          exact List.all_eq_true.mp coverRun28875 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28891 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28923 : a<28923
        ·
          exact List.all_eq_true.mp coverRun28907 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28923 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
