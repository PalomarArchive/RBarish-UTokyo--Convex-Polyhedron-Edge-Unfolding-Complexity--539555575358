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
private theorem partners28710_6467 : (List.range' 6467 5).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6472 : (List.range' 6472 5).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6477 : (List.range' 6477 5).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6482 : (List.range' 6482 5).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6487 : (List.range' 6487 5).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6492 : (List.range' 6492 5).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6497 : (List.range' 6497 7).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6504 : (List.range' 6504 10).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6514 : (List.range' 6514 10).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6524 : (List.range' 6524 10).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6534 : (List.range' 6534 10).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6544 : (List.range' 6544 10).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6554 : (List.range' 6554 10).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28710_6564 : (List.range' 6564 6).all (neighborCheck 28710)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28710 : (List.range' 28710 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28710 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28710_6467
        (checked_append 6472 5 5 partners28710_6472 partners28710_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28710_6482 partners28710_6487)
        (checked_append 6492 5 7 partners28710_6492 partners28710_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28710_6504
        (checked_append 6514 10 10 partners28710_6514 partners28710_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28710_6534 partners28710_6544)
        (checked_append 6554 10 6 partners28710_6554 partners28710_6564)))))

theorem coverRun28710 : (List.range' 28710 1).all checkCoverage=true :=
  cornerCoverage28710
set_option maxRecDepth 20000 in
theorem coverRun28711 : (List.range' 28711 2).all checkCoverage=true := indexed_coverage_range 28711 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28713_6467 : (List.range' 6467 5).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6472 : (List.range' 6472 5).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6477 : (List.range' 6477 5).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6482 : (List.range' 6482 5).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6487 : (List.range' 6487 5).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6492 : (List.range' 6492 5).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6497 : (List.range' 6497 7).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6504 : (List.range' 6504 10).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6514 : (List.range' 6514 10).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6524 : (List.range' 6524 10).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6534 : (List.range' 6534 10).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6544 : (List.range' 6544 10).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6554 : (List.range' 6554 10).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28713_6564 : (List.range' 6564 6).all (neighborCheck 28713)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28713 : (List.range' 28713 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28713 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28713_6467
        (checked_append 6472 5 5 partners28713_6472 partners28713_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28713_6482 partners28713_6487)
        (checked_append 6492 5 7 partners28713_6492 partners28713_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28713_6504
        (checked_append 6514 10 10 partners28713_6514 partners28713_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28713_6534 partners28713_6544)
        (checked_append 6554 10 6 partners28713_6554 partners28713_6564)))))

theorem coverRun28713 : (List.range' 28713 1).all checkCoverage=true :=
  cornerCoverage28713
set_option maxRecDepth 20000 in
theorem coverRun28714 : (List.range' 28714 2).all checkCoverage=true := indexed_coverage_range 28714 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28716_6467 : (List.range' 6467 5).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6472 : (List.range' 6472 5).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6477 : (List.range' 6477 5).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6482 : (List.range' 6482 5).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6487 : (List.range' 6487 5).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6492 : (List.range' 6492 5).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6497 : (List.range' 6497 7).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6504 : (List.range' 6504 10).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6514 : (List.range' 6514 10).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6524 : (List.range' 6524 10).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6534 : (List.range' 6534 10).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6544 : (List.range' 6544 10).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6554 : (List.range' 6554 10).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28716_6564 : (List.range' 6564 6).all (neighborCheck 28716)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28716 : (List.range' 28716 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28716 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28716_6467
        (checked_append 6472 5 5 partners28716_6472 partners28716_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28716_6482 partners28716_6487)
        (checked_append 6492 5 7 partners28716_6492 partners28716_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28716_6504
        (checked_append 6514 10 10 partners28716_6514 partners28716_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28716_6534 partners28716_6544)
        (checked_append 6554 10 6 partners28716_6554 partners28716_6564)))))

theorem coverRun28716 : (List.range' 28716 1).all checkCoverage=true :=
  cornerCoverage28716
set_option maxRecDepth 20000 in
theorem coverRun28717 : (List.range' 28717 2).all checkCoverage=true := indexed_coverage_range 28717 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28719_6467 : (List.range' 6467 5).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6472 : (List.range' 6472 5).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6477 : (List.range' 6477 5).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6482 : (List.range' 6482 5).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6487 : (List.range' 6487 5).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6492 : (List.range' 6492 5).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6497 : (List.range' 6497 7).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6504 : (List.range' 6504 10).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6514 : (List.range' 6514 10).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6524 : (List.range' 6524 10).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6534 : (List.range' 6534 10).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6544 : (List.range' 6544 10).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6554 : (List.range' 6554 10).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28719_6564 : (List.range' 6564 6).all (neighborCheck 28719)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28719 : (List.range' 28719 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28719 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28719_6467
        (checked_append 6472 5 5 partners28719_6472 partners28719_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28719_6482 partners28719_6487)
        (checked_append 6492 5 7 partners28719_6492 partners28719_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28719_6504
        (checked_append 6514 10 10 partners28719_6514 partners28719_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28719_6534 partners28719_6544)
        (checked_append 6554 10 6 partners28719_6554 partners28719_6564)))))

theorem coverRun28719 : (List.range' 28719 1).all checkCoverage=true :=
  cornerCoverage28719
set_option maxRecDepth 20000 in
theorem coverRun28720 : (List.range' 28720 2).all checkCoverage=true := indexed_coverage_range 28720 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar53_1 (a : Nat) (lo : 28710≤a) (hi : a<28722) : checkCoverage a=true := by
  by_cases s28716 : a<28716
  ·
    by_cases s28713 : a<28713
    ·
      by_cases s28711 : a<28711
      ·
        exact List.all_eq_true.mp coverRun28710 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28711 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28714 : a<28714
      ·
        exact List.all_eq_true.mp coverRun28713 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28714 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s28719 : a<28719
    ·
      by_cases s28717 : a<28717
      ·
        exact List.all_eq_true.mp coverRun28716 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28717 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28720 : a<28720
      ·
        exact List.all_eq_true.mp coverRun28719 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
