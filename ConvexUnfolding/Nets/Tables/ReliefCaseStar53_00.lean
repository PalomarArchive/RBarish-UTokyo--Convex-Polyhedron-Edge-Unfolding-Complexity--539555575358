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
theorem coverRun28620 : (List.range' 28620 16).all checkCoverage=true := indexed_coverage_range 28620 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28636 : (List.range' 28636 2).all checkCoverage=true := indexed_coverage_range 28636 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28638_1681 : (List.range' 1681 6).all (neighborCheck 28638)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28638_1687 : (List.range' 1687 5).all (neighborCheck 28638)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28638_1692 : (List.range' 1692 5).all (neighborCheck 28638)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28638_1697 : (List.range' 1697 30).all (neighborCheck 28638)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28638_1727 : (List.range' 1727 26).all (neighborCheck 28638)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28638_1753 : (List.range' 1753 5).all (neighborCheck 28638)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28638_1758 : (List.range' 1758 5).all (neighborCheck 28638)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28638_1763 : (List.range' 1763 2).all (neighborCheck 28638)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28638 : (List.range' 28638 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28638 1681 84 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 1681 46 38
    (checked_append 1681 11 35
      (checked_append 1681 6 5 partners28638_1681 partners28638_1687)
      (checked_append 1692 5 30 partners28638_1692 partners28638_1697))
    (checked_append 1727 31 7
      (checked_append 1727 26 5 partners28638_1727 partners28638_1753)
      (checked_append 1758 5 2 partners28638_1758 partners28638_1763))))

theorem coverRun28638 : (List.range' 28638 1).all checkCoverage=true :=
  cornerCoverage28638
set_option maxRecDepth 20000 in
theorem coverRun28639 : (List.range' 28639 7).all checkCoverage=true := indexed_coverage_range 28639 7 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28646_6467 : (List.range' 6467 5).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6472 : (List.range' 6472 5).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6477 : (List.range' 6477 5).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6482 : (List.range' 6482 5).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6487 : (List.range' 6487 5).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6492 : (List.range' 6492 5).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6497 : (List.range' 6497 7).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6504 : (List.range' 6504 10).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6514 : (List.range' 6514 10).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6524 : (List.range' 6524 10).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6534 : (List.range' 6534 10).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6544 : (List.range' 6544 10).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6554 : (List.range' 6554 10).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28646_6564 : (List.range' 6564 6).all (neighborCheck 28646)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28646 : (List.range' 28646 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28646 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28646_6467
        (checked_append 6472 5 5 partners28646_6472 partners28646_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28646_6482 partners28646_6487)
        (checked_append 6492 5 7 partners28646_6492 partners28646_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28646_6504
        (checked_append 6514 10 10 partners28646_6514 partners28646_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28646_6534 partners28646_6544)
        (checked_append 6554 10 6 partners28646_6554 partners28646_6564)))))

theorem coverRun28646 : (List.range' 28646 1).all checkCoverage=true :=
  cornerCoverage28646
set_option maxRecDepth 20000 in
theorem coverRun28647 : (List.range' 28647 16).all checkCoverage=true := indexed_coverage_range 28647 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28663 : (List.range' 28663 3).all checkCoverage=true := indexed_coverage_range 28663 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28666_6467 : (List.range' 6467 5).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6472 : (List.range' 6472 5).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6477 : (List.range' 6477 5).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6482 : (List.range' 6482 5).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6487 : (List.range' 6487 5).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6492 : (List.range' 6492 5).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6497 : (List.range' 6497 7).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6504 : (List.range' 6504 10).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6514 : (List.range' 6514 10).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6524 : (List.range' 6524 10).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6534 : (List.range' 6534 10).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6544 : (List.range' 6544 10).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6554 : (List.range' 6554 10).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28666_6564 : (List.range' 6564 6).all (neighborCheck 28666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28666 : (List.range' 28666 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28666 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28666_6467
        (checked_append 6472 5 5 partners28666_6472 partners28666_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28666_6482 partners28666_6487)
        (checked_append 6492 5 7 partners28666_6492 partners28666_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28666_6504
        (checked_append 6514 10 10 partners28666_6514 partners28666_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28666_6534 partners28666_6544)
        (checked_append 6554 10 6 partners28666_6554 partners28666_6564)))))

theorem coverRun28666 : (List.range' 28666 1).all checkCoverage=true :=
  cornerCoverage28666
set_option maxRecDepth 20000 in
theorem coverRun28667 : (List.range' 28667 16).all checkCoverage=true := indexed_coverage_range 28667 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28683 : (List.range' 28683 16).all checkCoverage=true := indexed_coverage_range 28683 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun28699 : (List.range' 28699 5).all checkCoverage=true := indexed_coverage_range 28699 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28704_6467 : (List.range' 6467 5).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6472 : (List.range' 6472 5).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6477 : (List.range' 6477 5).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6482 : (List.range' 6482 5).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6487 : (List.range' 6487 5).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6492 : (List.range' 6492 5).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6497 : (List.range' 6497 7).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6504 : (List.range' 6504 10).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6514 : (List.range' 6514 10).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6524 : (List.range' 6524 10).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6534 : (List.range' 6534 10).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6544 : (List.range' 6544 10).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6554 : (List.range' 6554 10).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28704_6564 : (List.range' 6564 6).all (neighborCheck 28704)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28704 : (List.range' 28704 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28704 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28704_6467
        (checked_append 6472 5 5 partners28704_6472 partners28704_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28704_6482 partners28704_6487)
        (checked_append 6492 5 7 partners28704_6492 partners28704_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28704_6504
        (checked_append 6514 10 10 partners28704_6514 partners28704_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28704_6534 partners28704_6544)
        (checked_append 6554 10 6 partners28704_6554 partners28704_6564)))))

theorem coverRun28704 : (List.range' 28704 1).all checkCoverage=true :=
  cornerCoverage28704
set_option maxRecDepth 20000 in
theorem coverRun28705 : (List.range' 28705 2).all checkCoverage=true := indexed_coverage_range 28705 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28707_6467 : (List.range' 6467 5).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6472 : (List.range' 6472 5).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6477 : (List.range' 6477 5).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6482 : (List.range' 6482 5).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6487 : (List.range' 6487 5).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6492 : (List.range' 6492 5).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6497 : (List.range' 6497 7).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6504 : (List.range' 6504 10).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6514 : (List.range' 6514 10).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6524 : (List.range' 6524 10).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6534 : (List.range' 6534 10).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6544 : (List.range' 6544 10).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6554 : (List.range' 6554 10).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28707_6564 : (List.range' 6564 6).all (neighborCheck 28707)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28707 : (List.range' 28707 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28707 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28707_6467
        (checked_append 6472 5 5 partners28707_6472 partners28707_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28707_6482 partners28707_6487)
        (checked_append 6492 5 7 partners28707_6492 partners28707_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28707_6504
        (checked_append 6514 10 10 partners28707_6514 partners28707_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28707_6534 partners28707_6544)
        (checked_append 6554 10 6 partners28707_6554 partners28707_6564)))))

theorem coverRun28707 : (List.range' 28707 1).all checkCoverage=true :=
  cornerCoverage28707
set_option maxRecDepth 20000 in
theorem coverRun28708 : (List.range' 28708 2).all checkCoverage=true := indexed_coverage_range 28708 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar53_0 (a : Nat) (lo : 28620≤a) (hi : a<28710) : checkCoverage a=true := by
  by_cases s28666 : a<28666
  ·
    by_cases s28639 : a<28639
    ·
      by_cases s28636 : a<28636
      ·
        exact List.all_eq_true.mp coverRun28620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28638 : a<28638
        ·
          exact List.all_eq_true.mp coverRun28636 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28638 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28647 : a<28647
      ·
        by_cases s28646 : a<28646
        ·
          exact List.all_eq_true.mp coverRun28639 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28646 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28663 : a<28663
        ·
          exact List.all_eq_true.mp coverRun28647 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28663 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s28704 : a<28704
    ·
      by_cases s28683 : a<28683
      ·
        by_cases s28667 : a<28667
        ·
          exact List.all_eq_true.mp coverRun28666 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28667 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28699 : a<28699
        ·
          exact List.all_eq_true.mp coverRun28683 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28699 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28707 : a<28707
      ·
        by_cases s28705 : a<28705
        ·
          exact List.all_eq_true.mp coverRun28704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28705 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28708 : a<28708
        ·
          exact List.all_eq_true.mp coverRun28707 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun28708 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
