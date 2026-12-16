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
private theorem partners32010_6467 : (List.range' 6467 5).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6472 : (List.range' 6472 5).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6477 : (List.range' 6477 5).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6482 : (List.range' 6482 5).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6487 : (List.range' 6487 5).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6492 : (List.range' 6492 5).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6497 : (List.range' 6497 7).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6504 : (List.range' 6504 10).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6514 : (List.range' 6514 10).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6524 : (List.range' 6524 10).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6534 : (List.range' 6534 10).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6544 : (List.range' 6544 10).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6554 : (List.range' 6554 10).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32010_6564 : (List.range' 6564 6).all (neighborCheck 32010)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32010 : (List.range' 32010 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32010 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32010_6467
        (checked_append 6472 5 5 partners32010_6472 partners32010_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32010_6482 partners32010_6487)
        (checked_append 6492 5 7 partners32010_6492 partners32010_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32010_6504
        (checked_append 6514 10 10 partners32010_6514 partners32010_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32010_6534 partners32010_6544)
        (checked_append 6554 10 6 partners32010_6554 partners32010_6564)))))

theorem coverRun32010 : (List.range' 32010 1).all checkCoverage=true :=
  cornerCoverage32010
set_option maxRecDepth 20000 in
theorem coverRun32011 : (List.range' 32011 2).all checkCoverage=true := indexed_coverage_range 32011 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32013_6467 : (List.range' 6467 5).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6472 : (List.range' 6472 5).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6477 : (List.range' 6477 5).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6482 : (List.range' 6482 5).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6487 : (List.range' 6487 5).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6492 : (List.range' 6492 5).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6497 : (List.range' 6497 7).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6504 : (List.range' 6504 10).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6514 : (List.range' 6514 10).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6524 : (List.range' 6524 10).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6534 : (List.range' 6534 10).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6544 : (List.range' 6544 10).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6554 : (List.range' 6554 10).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32013_6564 : (List.range' 6564 6).all (neighborCheck 32013)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32013 : (List.range' 32013 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32013 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32013_6467
        (checked_append 6472 5 5 partners32013_6472 partners32013_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32013_6482 partners32013_6487)
        (checked_append 6492 5 7 partners32013_6492 partners32013_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32013_6504
        (checked_append 6514 10 10 partners32013_6514 partners32013_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32013_6534 partners32013_6544)
        (checked_append 6554 10 6 partners32013_6554 partners32013_6564)))))

theorem coverRun32013 : (List.range' 32013 1).all checkCoverage=true :=
  cornerCoverage32013
set_option maxRecDepth 20000 in
theorem coverRun32014 : (List.range' 32014 2).all checkCoverage=true := indexed_coverage_range 32014 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32016_6467 : (List.range' 6467 5).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6472 : (List.range' 6472 5).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6477 : (List.range' 6477 5).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6482 : (List.range' 6482 5).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6487 : (List.range' 6487 5).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6492 : (List.range' 6492 5).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6497 : (List.range' 6497 7).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6504 : (List.range' 6504 10).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6514 : (List.range' 6514 10).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6524 : (List.range' 6524 10).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6534 : (List.range' 6534 10).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6544 : (List.range' 6544 10).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6554 : (List.range' 6554 10).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32016_6564 : (List.range' 6564 6).all (neighborCheck 32016)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32016 : (List.range' 32016 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32016 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32016_6467
        (checked_append 6472 5 5 partners32016_6472 partners32016_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32016_6482 partners32016_6487)
        (checked_append 6492 5 7 partners32016_6492 partners32016_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32016_6504
        (checked_append 6514 10 10 partners32016_6514 partners32016_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32016_6534 partners32016_6544)
        (checked_append 6554 10 6 partners32016_6554 partners32016_6564)))))

theorem coverRun32016 : (List.range' 32016 1).all checkCoverage=true :=
  cornerCoverage32016
set_option maxRecDepth 20000 in
theorem coverRun32017 : (List.range' 32017 2).all checkCoverage=true := indexed_coverage_range 32017 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32019_6467 : (List.range' 6467 5).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6472 : (List.range' 6472 5).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6477 : (List.range' 6477 5).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6482 : (List.range' 6482 5).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6487 : (List.range' 6487 5).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6492 : (List.range' 6492 5).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6497 : (List.range' 6497 7).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6504 : (List.range' 6504 10).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6514 : (List.range' 6514 10).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6524 : (List.range' 6524 10).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6534 : (List.range' 6534 10).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6544 : (List.range' 6544 10).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6554 : (List.range' 6554 10).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32019_6564 : (List.range' 6564 6).all (neighborCheck 32019)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32019 : (List.range' 32019 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32019 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32019_6467
        (checked_append 6472 5 5 partners32019_6472 partners32019_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32019_6482 partners32019_6487)
        (checked_append 6492 5 7 partners32019_6492 partners32019_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32019_6504
        (checked_append 6514 10 10 partners32019_6514 partners32019_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32019_6534 partners32019_6544)
        (checked_append 6554 10 6 partners32019_6554 partners32019_6564)))))

theorem coverRun32019 : (List.range' 32019 1).all checkCoverage=true :=
  cornerCoverage32019
set_option maxRecDepth 20000 in
theorem coverRun32020 : (List.range' 32020 2).all checkCoverage=true := indexed_coverage_range 32020 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar59_5 (a : Nat) (lo : 32010≤a) (hi : a<32022) : checkCoverage a=true := by
  by_cases s32016 : a<32016
  ·
    by_cases s32013 : a<32013
    ·
      by_cases s32011 : a<32011
      ·
        exact List.all_eq_true.mp coverRun32010 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32011 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32014 : a<32014
      ·
        exact List.all_eq_true.mp coverRun32013 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32019 : a<32019
    ·
      by_cases s32017 : a<32017
      ·
        exact List.all_eq_true.mp coverRun32016 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32017 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32020 : a<32020
      ·
        exact List.all_eq_true.mp coverRun32019 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun32020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
