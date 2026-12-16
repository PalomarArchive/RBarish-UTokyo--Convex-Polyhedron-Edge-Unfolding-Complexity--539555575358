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
private theorem partners28722_6467 : (List.range' 6467 5).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6472 : (List.range' 6472 5).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6477 : (List.range' 6477 5).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6482 : (List.range' 6482 5).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6487 : (List.range' 6487 5).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6492 : (List.range' 6492 5).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6497 : (List.range' 6497 7).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6504 : (List.range' 6504 10).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6514 : (List.range' 6514 10).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6524 : (List.range' 6524 10).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6534 : (List.range' 6534 10).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6544 : (List.range' 6544 10).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6554 : (List.range' 6554 10).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28722_6564 : (List.range' 6564 6).all (neighborCheck 28722)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28722 : (List.range' 28722 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28722 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28722_6467
        (checked_append 6472 5 5 partners28722_6472 partners28722_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28722_6482 partners28722_6487)
        (checked_append 6492 5 7 partners28722_6492 partners28722_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28722_6504
        (checked_append 6514 10 10 partners28722_6514 partners28722_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28722_6534 partners28722_6544)
        (checked_append 6554 10 6 partners28722_6554 partners28722_6564)))))

theorem coverRun28722 : (List.range' 28722 1).all checkCoverage=true :=
  cornerCoverage28722
set_option maxRecDepth 20000 in
theorem coverRun28723 : (List.range' 28723 2).all checkCoverage=true := indexed_coverage_range 28723 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28725_6467 : (List.range' 6467 5).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6472 : (List.range' 6472 5).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6477 : (List.range' 6477 5).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6482 : (List.range' 6482 5).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6487 : (List.range' 6487 5).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6492 : (List.range' 6492 5).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6497 : (List.range' 6497 7).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6504 : (List.range' 6504 10).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6514 : (List.range' 6514 10).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6524 : (List.range' 6524 10).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6534 : (List.range' 6534 10).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6544 : (List.range' 6544 10).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6554 : (List.range' 6554 10).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28725_6564 : (List.range' 6564 6).all (neighborCheck 28725)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28725 : (List.range' 28725 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28725 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28725_6467
        (checked_append 6472 5 5 partners28725_6472 partners28725_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28725_6482 partners28725_6487)
        (checked_append 6492 5 7 partners28725_6492 partners28725_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28725_6504
        (checked_append 6514 10 10 partners28725_6514 partners28725_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28725_6534 partners28725_6544)
        (checked_append 6554 10 6 partners28725_6554 partners28725_6564)))))

theorem coverRun28725 : (List.range' 28725 1).all checkCoverage=true :=
  cornerCoverage28725
set_option maxRecDepth 20000 in
theorem coverRun28726 : (List.range' 28726 2).all checkCoverage=true := indexed_coverage_range 28726 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28728_6467 : (List.range' 6467 5).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6472 : (List.range' 6472 5).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6477 : (List.range' 6477 5).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6482 : (List.range' 6482 5).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6487 : (List.range' 6487 5).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6492 : (List.range' 6492 5).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6497 : (List.range' 6497 7).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6504 : (List.range' 6504 10).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6514 : (List.range' 6514 10).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6524 : (List.range' 6524 10).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6534 : (List.range' 6534 10).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6544 : (List.range' 6544 10).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6554 : (List.range' 6554 10).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28728_6564 : (List.range' 6564 6).all (neighborCheck 28728)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28728 : (List.range' 28728 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28728 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28728_6467
        (checked_append 6472 5 5 partners28728_6472 partners28728_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28728_6482 partners28728_6487)
        (checked_append 6492 5 7 partners28728_6492 partners28728_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28728_6504
        (checked_append 6514 10 10 partners28728_6514 partners28728_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28728_6534 partners28728_6544)
        (checked_append 6554 10 6 partners28728_6554 partners28728_6564)))))

theorem coverRun28728 : (List.range' 28728 1).all checkCoverage=true :=
  cornerCoverage28728
set_option maxRecDepth 20000 in
theorem coverRun28729 : (List.range' 28729 2).all checkCoverage=true := indexed_coverage_range 28729 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28731_6467 : (List.range' 6467 5).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6472 : (List.range' 6472 5).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6477 : (List.range' 6477 5).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6482 : (List.range' 6482 5).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6487 : (List.range' 6487 5).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6492 : (List.range' 6492 5).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6497 : (List.range' 6497 7).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6504 : (List.range' 6504 10).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6514 : (List.range' 6514 10).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6524 : (List.range' 6524 10).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6534 : (List.range' 6534 10).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6544 : (List.range' 6544 10).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6554 : (List.range' 6554 10).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28731_6564 : (List.range' 6564 6).all (neighborCheck 28731)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28731 : (List.range' 28731 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28731 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28731_6467
        (checked_append 6472 5 5 partners28731_6472 partners28731_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28731_6482 partners28731_6487)
        (checked_append 6492 5 7 partners28731_6492 partners28731_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28731_6504
        (checked_append 6514 10 10 partners28731_6514 partners28731_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28731_6534 partners28731_6544)
        (checked_append 6554 10 6 partners28731_6554 partners28731_6564)))))

theorem coverRun28731 : (List.range' 28731 1).all checkCoverage=true :=
  cornerCoverage28731
set_option maxRecDepth 20000 in
theorem coverRun28732 : (List.range' 28732 2).all checkCoverage=true := indexed_coverage_range 28732 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar53_2 (a : Nat) (lo : 28722≤a) (hi : a<28734) : checkCoverage a=true := by
  by_cases s28728 : a<28728
  ·
    by_cases s28725 : a<28725
    ·
      by_cases s28723 : a<28723
      ·
        exact List.all_eq_true.mp coverRun28722 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28723 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28726 : a<28726
      ·
        exact List.all_eq_true.mp coverRun28725 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28726 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s28731 : a<28731
    ·
      by_cases s28729 : a<28729
      ·
        exact List.all_eq_true.mp coverRun28728 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28729 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28732 : a<28732
      ·
        exact List.all_eq_true.mp coverRun28731 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28732 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
