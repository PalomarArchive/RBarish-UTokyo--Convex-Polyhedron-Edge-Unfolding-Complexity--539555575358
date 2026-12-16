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
theorem coverRun28926 : (List.range' 28926 16).all checkCoverage=true := indexed_coverage_range 28926 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28942 : (List.range' 28942 16).all checkCoverage=true := indexed_coverage_range 28942 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28958 : (List.range' 28958 16).all checkCoverage=true := indexed_coverage_range 28958 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28974 : (List.range' 28974 16).all checkCoverage=true := indexed_coverage_range 28974 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28990 : (List.range' 28990 16).all checkCoverage=true := indexed_coverage_range 28990 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun29006 : (List.range' 29006 16).all checkCoverage=true := indexed_coverage_range 29006 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun29022 : (List.range' 29022 16).all checkCoverage=true := indexed_coverage_range 29022 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun29038 : (List.range' 29038 14).all checkCoverage=true := indexed_coverage_range 29038 14 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners29052_6467 : (List.range' 6467 5).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6472 : (List.range' 6472 5).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6477 : (List.range' 6477 5).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6482 : (List.range' 6482 5).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6487 : (List.range' 6487 5).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6492 : (List.range' 6492 5).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6497 : (List.range' 6497 7).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6504 : (List.range' 6504 10).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6514 : (List.range' 6514 10).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6524 : (List.range' 6524 10).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6534 : (List.range' 6534 10).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6544 : (List.range' 6544 10).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6554 : (List.range' 6554 10).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners29052_6564 : (List.range' 6564 6).all (neighborCheck 29052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage29052 : (List.range' 29052 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 29052 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners29052_6467
        (checked_append 6472 5 5 partners29052_6472 partners29052_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners29052_6482 partners29052_6487)
        (checked_append 6492 5 7 partners29052_6492 partners29052_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners29052_6504
        (checked_append 6514 10 10 partners29052_6514 partners29052_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners29052_6534 partners29052_6544)
        (checked_append 6554 10 6 partners29052_6554 partners29052_6564)))))

theorem coverRun29052 : (List.range' 29052 1).all checkCoverage=true :=
  cornerCoverage29052
set_option maxRecDepth 20000 in
theorem coverRun29053 : (List.range' 29053 16).all checkCoverage=true := indexed_coverage_range 29053 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun29069 : (List.range' 29069 16).all checkCoverage=true := indexed_coverage_range 29069 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun29085 : (List.range' 29085 16).all checkCoverage=true := indexed_coverage_range 29085 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun29101 : (List.range' 29101 5).all checkCoverage=true := indexed_coverage_range 29101 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar53_5 (a : Nat) (lo : 28926≤a) (hi : a<29106) : checkCoverage a=true := by
  by_cases s29022 : a<29022
  ·
    by_cases s28974 : a<28974
    ·
      by_cases s28942 : a<28942
      ·
        exact List.all_eq_true.mp coverRun28926 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28958 : a<28958
        ·
          exact List.all_eq_true.mp coverRun28942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28958 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28990 : a<28990
      ·
        exact List.all_eq_true.mp coverRun28974 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29006 : a<29006
        ·
          exact List.all_eq_true.mp coverRun28990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun29006 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s29053 : a<29053
    ·
      by_cases s29038 : a<29038
      ·
        exact List.all_eq_true.mp coverRun29022 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29052 : a<29052
        ·
          exact List.all_eq_true.mp coverRun29038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun29052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s29085 : a<29085
      ·
        by_cases s29069 : a<29069
        ·
          exact List.all_eq_true.mp coverRun29053 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun29069 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29101 : a<29101
        ·
          exact List.all_eq_true.mp coverRun29085 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun29101 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
