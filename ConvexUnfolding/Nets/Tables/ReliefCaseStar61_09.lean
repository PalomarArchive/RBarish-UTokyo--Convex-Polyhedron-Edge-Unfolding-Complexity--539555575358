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
private theorem partners33222_9513 : (List.range' 9513 5).all (neighborCheck 33222)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33222_9518 : (List.range' 9518 6).all (neighborCheck 33222)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33222_9524 : (List.range' 9524 5).all (neighborCheck 33222)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33222_9529 : (List.range' 9529 3).all (neighborCheck 33222)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33222 : (List.range' 33222 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33222 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 5 6 partners33222_9513 partners33222_9518)
    (checked_append 9524 5 3 partners33222_9524 partners33222_9529)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33223 : (List.range' 33223 2).all checkCoverage=true := indexed_coverage_range 33223 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33222 : (List.range' 33222 3).all checkCoverage=true :=
  (checked_append 33222 1 2 cornerCoverage33222 cornerBlock33223)
set_option maxRecDepth 20000 in
private theorem partners33225_9513 : (List.range' 9513 5).all (neighborCheck 33225)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33225_9518 : (List.range' 9518 6).all (neighborCheck 33225)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33225_9524 : (List.range' 9524 5).all (neighborCheck 33225)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33225_9529 : (List.range' 9529 3).all (neighborCheck 33225)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33225 : (List.range' 33225 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33225 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 5 6 partners33225_9513 partners33225_9518)
    (checked_append 9524 5 3 partners33225_9524 partners33225_9529)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33226 : (List.range' 33226 2).all checkCoverage=true := indexed_coverage_range 33226 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33225 : (List.range' 33225 3).all checkCoverage=true :=
  (checked_append 33225 1 2 cornerCoverage33225 cornerBlock33226)
set_option maxRecDepth 20000 in
private theorem partners33228_9513 : (List.range' 9513 5).all (neighborCheck 33228)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33228_9518 : (List.range' 9518 6).all (neighborCheck 33228)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33228_9524 : (List.range' 9524 5).all (neighborCheck 33228)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33228_9529 : (List.range' 9529 3).all (neighborCheck 33228)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33228 : (List.range' 33228 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33228 9513 19 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 9513 11 8
    (checked_append 9513 5 6 partners33228_9513 partners33228_9518)
    (checked_append 9524 5 3 partners33228_9524 partners33228_9529)))

theorem coverRun33228 : (List.range' 33228 1).all checkCoverage=true :=
  cornerCoverage33228
set_option maxRecDepth 20000 in
private theorem partners33229_10847 : (List.range' 10847 6).all (neighborCheck 33229)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33229_10853 : (List.range' 10853 5).all (neighborCheck 33229)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33229_10858 : (List.range' 10858 5).all (neighborCheck 33229)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33229_10863 : (List.range' 10863 2).all (neighborCheck 33229)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33229 : (List.range' 33229 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33229 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 6 5 partners33229_10847 partners33229_10853)
    (checked_append 10858 5 2 partners33229_10858 partners33229_10863)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33230 : (List.range' 33230 1).all checkCoverage=true := indexed_coverage_range 33230 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33229 : (List.range' 33229 2).all checkCoverage=true :=
  (checked_append 33229 1 1 cornerCoverage33229 cornerBlock33230)
set_option maxRecDepth 20000 in
private theorem partners33231_6570 : (List.range' 6570 6).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6576 : (List.range' 6576 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6581 : (List.range' 6581 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6586 : (List.range' 6586 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6591 : (List.range' 6591 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6596 : (List.range' 6596 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6601 : (List.range' 6601 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6606 : (List.range' 6606 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6611 : (List.range' 6611 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6616 : (List.range' 6616 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6621 : (List.range' 6621 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6626 : (List.range' 6626 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6631 : (List.range' 6631 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6636 : (List.range' 6636 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6641 : (List.range' 6641 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6646 : (List.range' 6646 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6651 : (List.range' 6651 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6656 : (List.range' 6656 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6661 : (List.range' 6661 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6666 : (List.range' 6666 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6671 : (List.range' 6671 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6676 : (List.range' 6676 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6681 : (List.range' 6681 5).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33231_6686 : (List.range' 6686 3).all (neighborCheck 33231)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33231 : (List.range' 33231 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33231 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 6 10
          partners33231_6570
          (checked_append 6576 5 5 partners33231_6576 partners33231_6581))
        (checked_append 6586 5 10
          partners33231_6586
          (checked_append 6591 5 5 partners33231_6591 partners33231_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33231_6601
          (checked_append 6606 5 5 partners33231_6606 partners33231_6611))
        (checked_append 6616 5 10
          partners33231_6616
          (checked_append 6621 5 5 partners33231_6621 partners33231_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33231_6631
          (checked_append 6636 5 5 partners33231_6636 partners33231_6641))
        (checked_append 6646 5 10
          partners33231_6646
          (checked_append 6651 5 5 partners33231_6651 partners33231_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33231_6661
          (checked_append 6666 5 5 partners33231_6666 partners33231_6671))
        (checked_append 6676 5 8
          partners33231_6676
          (checked_append 6681 5 3 partners33231_6681 partners33231_6686))))))

theorem coverRun33231 : (List.range' 33231 1).all checkCoverage=true :=
  cornerCoverage33231
set_option maxRecDepth 20000 in
private theorem cornerBlock33232 : (List.range' 33232 1).all checkCoverage=true := indexed_coverage_range 33232 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33233_12827 : (List.range' 12827 5).all (neighborCheck 33233)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33233_12832 : (List.range' 12832 6).all (neighborCheck 33233)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33233_12838 : (List.range' 12838 5).all (neighborCheck 33233)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33233_12843 : (List.range' 12843 5).all (neighborCheck 33233)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33233_12848 : (List.range' 12848 1).all (neighborCheck 33233)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33233 : (List.range' 33233 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33233 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 5 6 partners33233_12827 partners33233_12832)
    (checked_append 12838 5 6
      partners33233_12838
      (checked_append 12843 5 1 partners33233_12843 partners33233_12848))))

theorem coverRun33232 : (List.range' 33232 2).all checkCoverage=true :=
  (checked_append 33232 1 1 cornerBlock33232 cornerCoverage33233)
theorem coverageStar61_9 (a : Nat) (lo : 33222≤a) (hi : a<33234) : checkCoverage a=true := by
  by_cases s33229 : a<33229
  ·
    by_cases s33225 : a<33225
    ·
      exact List.all_eq_true.mp coverRun33222 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33228 : a<33228
      ·
        exact List.all_eq_true.mp coverRun33225 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33228 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33231 : a<33231
    ·
      exact List.all_eq_true.mp coverRun33229 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33232 : a<33232
      ·
        exact List.all_eq_true.mp coverRun33231 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33232 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
