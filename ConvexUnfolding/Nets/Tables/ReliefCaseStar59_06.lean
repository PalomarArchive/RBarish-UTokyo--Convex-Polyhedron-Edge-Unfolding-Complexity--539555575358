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
private theorem partners32022_6467 : (List.range' 6467 5).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6472 : (List.range' 6472 5).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6477 : (List.range' 6477 5).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6482 : (List.range' 6482 5).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6487 : (List.range' 6487 5).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6492 : (List.range' 6492 5).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6497 : (List.range' 6497 7).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6504 : (List.range' 6504 10).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6514 : (List.range' 6514 10).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6524 : (List.range' 6524 10).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6534 : (List.range' 6534 10).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6544 : (List.range' 6544 10).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6554 : (List.range' 6554 10).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32022_6564 : (List.range' 6564 6).all (neighborCheck 32022)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32022 : (List.range' 32022 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32022 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32022_6467
        (checked_append 6472 5 5 partners32022_6472 partners32022_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32022_6482 partners32022_6487)
        (checked_append 6492 5 7 partners32022_6492 partners32022_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32022_6504
        (checked_append 6514 10 10 partners32022_6514 partners32022_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32022_6534 partners32022_6544)
        (checked_append 6554 10 6 partners32022_6554 partners32022_6564)))))

theorem coverRun32022 : (List.range' 32022 1).all checkCoverage=true :=
  cornerCoverage32022
set_option maxRecDepth 20000 in
theorem coverRun32023 : (List.range' 32023 2).all checkCoverage=true := indexed_coverage_range 32023 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32025_6467 : (List.range' 6467 5).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6472 : (List.range' 6472 5).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6477 : (List.range' 6477 5).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6482 : (List.range' 6482 5).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6487 : (List.range' 6487 5).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6492 : (List.range' 6492 5).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6497 : (List.range' 6497 7).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6504 : (List.range' 6504 10).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6514 : (List.range' 6514 10).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6524 : (List.range' 6524 10).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6534 : (List.range' 6534 10).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6544 : (List.range' 6544 10).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6554 : (List.range' 6554 10).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32025_6564 : (List.range' 6564 6).all (neighborCheck 32025)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32025 : (List.range' 32025 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32025 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32025_6467
        (checked_append 6472 5 5 partners32025_6472 partners32025_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32025_6482 partners32025_6487)
        (checked_append 6492 5 7 partners32025_6492 partners32025_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32025_6504
        (checked_append 6514 10 10 partners32025_6514 partners32025_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32025_6534 partners32025_6544)
        (checked_append 6554 10 6 partners32025_6554 partners32025_6564)))))

theorem coverRun32025 : (List.range' 32025 1).all checkCoverage=true :=
  cornerCoverage32025
set_option maxRecDepth 20000 in
theorem coverRun32026 : (List.range' 32026 2).all checkCoverage=true := indexed_coverage_range 32026 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32028_6467 : (List.range' 6467 5).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6472 : (List.range' 6472 5).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6477 : (List.range' 6477 5).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6482 : (List.range' 6482 5).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6487 : (List.range' 6487 5).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6492 : (List.range' 6492 5).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6497 : (List.range' 6497 7).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6504 : (List.range' 6504 10).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6514 : (List.range' 6514 10).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6524 : (List.range' 6524 10).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6534 : (List.range' 6534 10).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6544 : (List.range' 6544 10).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6554 : (List.range' 6554 10).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32028_6564 : (List.range' 6564 6).all (neighborCheck 32028)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32028 : (List.range' 32028 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32028 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32028_6467
        (checked_append 6472 5 5 partners32028_6472 partners32028_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32028_6482 partners32028_6487)
        (checked_append 6492 5 7 partners32028_6492 partners32028_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32028_6504
        (checked_append 6514 10 10 partners32028_6514 partners32028_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32028_6534 partners32028_6544)
        (checked_append 6554 10 6 partners32028_6554 partners32028_6564)))))

theorem coverRun32028 : (List.range' 32028 1).all checkCoverage=true :=
  cornerCoverage32028
set_option maxRecDepth 20000 in
theorem coverRun32029 : (List.range' 32029 2).all checkCoverage=true := indexed_coverage_range 32029 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32031_6467 : (List.range' 6467 5).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6472 : (List.range' 6472 5).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6477 : (List.range' 6477 5).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6482 : (List.range' 6482 5).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6487 : (List.range' 6487 5).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6492 : (List.range' 6492 5).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6497 : (List.range' 6497 7).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6504 : (List.range' 6504 10).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6514 : (List.range' 6514 10).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6524 : (List.range' 6524 10).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6534 : (List.range' 6534 10).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6544 : (List.range' 6544 10).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6554 : (List.range' 6554 10).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32031_6564 : (List.range' 6564 6).all (neighborCheck 32031)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32031 : (List.range' 32031 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32031 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32031_6467
        (checked_append 6472 5 5 partners32031_6472 partners32031_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32031_6482 partners32031_6487)
        (checked_append 6492 5 7 partners32031_6492 partners32031_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32031_6504
        (checked_append 6514 10 10 partners32031_6514 partners32031_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32031_6534 partners32031_6544)
        (checked_append 6554 10 6 partners32031_6554 partners32031_6564)))))

theorem coverRun32031 : (List.range' 32031 1).all checkCoverage=true :=
  cornerCoverage32031
set_option maxRecDepth 20000 in
theorem coverRun32032 : (List.range' 32032 2).all checkCoverage=true := indexed_coverage_range 32032 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar59_6 (a : Nat) (lo : 32022≤a) (hi : a<32034) : checkCoverage a=true := by
  by_cases s32028 : a<32028
  ·
    by_cases s32025 : a<32025
    ·
      by_cases s32023 : a<32023
      ·
        exact List.all_eq_true.mp coverRun32022 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32023 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32026 : a<32026
      ·
        exact List.all_eq_true.mp coverRun32025 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32026 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32031 : a<32031
    ·
      by_cases s32029 : a<32029
      ·
        exact List.all_eq_true.mp coverRun32028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32029 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32032 : a<32032
      ·
        exact List.all_eq_true.mp coverRun32031 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32032 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
