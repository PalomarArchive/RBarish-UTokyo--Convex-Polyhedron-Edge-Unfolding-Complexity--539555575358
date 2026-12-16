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
private theorem partners28734_6467 : (List.range' 6467 5).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6472 : (List.range' 6472 5).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6477 : (List.range' 6477 5).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6482 : (List.range' 6482 5).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6487 : (List.range' 6487 5).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6492 : (List.range' 6492 5).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6497 : (List.range' 6497 7).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6504 : (List.range' 6504 10).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6514 : (List.range' 6514 10).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6524 : (List.range' 6524 10).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6534 : (List.range' 6534 10).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6544 : (List.range' 6544 10).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6554 : (List.range' 6554 10).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28734_6564 : (List.range' 6564 6).all (neighborCheck 28734)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28734 : (List.range' 28734 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28734 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28734_6467
        (checked_append 6472 5 5 partners28734_6472 partners28734_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28734_6482 partners28734_6487)
        (checked_append 6492 5 7 partners28734_6492 partners28734_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28734_6504
        (checked_append 6514 10 10 partners28734_6514 partners28734_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28734_6534 partners28734_6544)
        (checked_append 6554 10 6 partners28734_6554 partners28734_6564)))))

theorem coverRun28734 : (List.range' 28734 1).all checkCoverage=true :=
  cornerCoverage28734
set_option maxRecDepth 20000 in
theorem coverRun28735 : (List.range' 28735 2).all checkCoverage=true := indexed_coverage_range 28735 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28737_6467 : (List.range' 6467 5).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6472 : (List.range' 6472 5).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6477 : (List.range' 6477 5).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6482 : (List.range' 6482 5).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6487 : (List.range' 6487 5).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6492 : (List.range' 6492 5).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6497 : (List.range' 6497 7).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6504 : (List.range' 6504 10).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6514 : (List.range' 6514 10).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6524 : (List.range' 6524 10).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6534 : (List.range' 6534 10).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6544 : (List.range' 6544 10).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6554 : (List.range' 6554 10).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28737_6564 : (List.range' 6564 6).all (neighborCheck 28737)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28737 : (List.range' 28737 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28737 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28737_6467
        (checked_append 6472 5 5 partners28737_6472 partners28737_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28737_6482 partners28737_6487)
        (checked_append 6492 5 7 partners28737_6492 partners28737_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28737_6504
        (checked_append 6514 10 10 partners28737_6514 partners28737_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28737_6534 partners28737_6544)
        (checked_append 6554 10 6 partners28737_6554 partners28737_6564)))))

theorem coverRun28737 : (List.range' 28737 1).all checkCoverage=true :=
  cornerCoverage28737
set_option maxRecDepth 20000 in
theorem coverRun28738 : (List.range' 28738 2).all checkCoverage=true := indexed_coverage_range 28738 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28740_6467 : (List.range' 6467 5).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6472 : (List.range' 6472 5).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6477 : (List.range' 6477 5).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6482 : (List.range' 6482 5).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6487 : (List.range' 6487 5).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6492 : (List.range' 6492 5).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6497 : (List.range' 6497 7).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6504 : (List.range' 6504 10).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6514 : (List.range' 6514 10).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6524 : (List.range' 6524 10).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6534 : (List.range' 6534 10).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6544 : (List.range' 6544 10).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6554 : (List.range' 6554 10).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28740_6564 : (List.range' 6564 6).all (neighborCheck 28740)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28740 : (List.range' 28740 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28740 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28740_6467
        (checked_append 6472 5 5 partners28740_6472 partners28740_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28740_6482 partners28740_6487)
        (checked_append 6492 5 7 partners28740_6492 partners28740_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28740_6504
        (checked_append 6514 10 10 partners28740_6514 partners28740_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28740_6534 partners28740_6544)
        (checked_append 6554 10 6 partners28740_6554 partners28740_6564)))))

theorem coverRun28740 : (List.range' 28740 1).all checkCoverage=true :=
  cornerCoverage28740
set_option maxRecDepth 20000 in
theorem coverRun28741 : (List.range' 28741 2).all checkCoverage=true := indexed_coverage_range 28741 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners28743_6467 : (List.range' 6467 5).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6472 : (List.range' 6472 5).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6477 : (List.range' 6477 5).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6482 : (List.range' 6482 5).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6487 : (List.range' 6487 5).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6492 : (List.range' 6492 5).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6497 : (List.range' 6497 7).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6504 : (List.range' 6504 10).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6514 : (List.range' 6514 10).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6524 : (List.range' 6524 10).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6534 : (List.range' 6534 10).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6544 : (List.range' 6544 10).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6554 : (List.range' 6554 10).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners28743_6564 : (List.range' 6564 6).all (neighborCheck 28743)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage28743 : (List.range' 28743 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 28743 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners28743_6467
        (checked_append 6472 5 5 partners28743_6472 partners28743_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners28743_6482 partners28743_6487)
        (checked_append 6492 5 7 partners28743_6492 partners28743_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners28743_6504
        (checked_append 6514 10 10 partners28743_6514 partners28743_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners28743_6534 partners28743_6544)
        (checked_append 6554 10 6 partners28743_6554 partners28743_6564)))))

theorem coverRun28743 : (List.range' 28743 1).all checkCoverage=true :=
  cornerCoverage28743
set_option maxRecDepth 20000 in
theorem coverRun28744 : (List.range' 28744 2).all checkCoverage=true := indexed_coverage_range 28744 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar53_3 (a : Nat) (lo : 28734≤a) (hi : a<28746) : checkCoverage a=true := by
  by_cases s28740 : a<28740
  ·
    by_cases s28737 : a<28737
    ·
      by_cases s28735 : a<28735
      ·
        exact List.all_eq_true.mp coverRun28734 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28735 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28738 : a<28738
      ·
        exact List.all_eq_true.mp coverRun28737 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28738 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s28743 : a<28743
    ·
      by_cases s28741 : a<28741
      ·
        exact List.all_eq_true.mp coverRun28740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28741 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28744 : a<28744
      ·
        exact List.all_eq_true.mp coverRun28743 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun28744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
