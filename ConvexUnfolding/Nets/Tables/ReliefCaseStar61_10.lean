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
private theorem partners33234_6570 : (List.range' 6570 6).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6576 : (List.range' 6576 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6581 : (List.range' 6581 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6586 : (List.range' 6586 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6591 : (List.range' 6591 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6596 : (List.range' 6596 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6601 : (List.range' 6601 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6606 : (List.range' 6606 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6611 : (List.range' 6611 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6616 : (List.range' 6616 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6621 : (List.range' 6621 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6626 : (List.range' 6626 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6631 : (List.range' 6631 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6636 : (List.range' 6636 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6641 : (List.range' 6641 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6646 : (List.range' 6646 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6651 : (List.range' 6651 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6656 : (List.range' 6656 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6661 : (List.range' 6661 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6666 : (List.range' 6666 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6671 : (List.range' 6671 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6676 : (List.range' 6676 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6681 : (List.range' 6681 5).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33234_6686 : (List.range' 6686 3).all (neighborCheck 33234)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33234 : (List.range' 33234 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33234 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 6 10
          partners33234_6570
          (checked_append 6576 5 5 partners33234_6576 partners33234_6581))
        (checked_append 6586 5 10
          partners33234_6586
          (checked_append 6591 5 5 partners33234_6591 partners33234_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33234_6601
          (checked_append 6606 5 5 partners33234_6606 partners33234_6611))
        (checked_append 6616 5 10
          partners33234_6616
          (checked_append 6621 5 5 partners33234_6621 partners33234_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33234_6631
          (checked_append 6636 5 5 partners33234_6636 partners33234_6641))
        (checked_append 6646 5 10
          partners33234_6646
          (checked_append 6651 5 5 partners33234_6651 partners33234_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33234_6661
          (checked_append 6666 5 5 partners33234_6666 partners33234_6671))
        (checked_append 6676 5 8
          partners33234_6676
          (checked_append 6681 5 3 partners33234_6681 partners33234_6686))))))

theorem coverRun33234 : (List.range' 33234 1).all checkCoverage=true :=
  cornerCoverage33234
set_option maxRecDepth 20000 in
private theorem cornerBlock33235 : (List.range' 33235 1).all checkCoverage=true := indexed_coverage_range 33235 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33236_11297 : (List.range' 11297 6).all (neighborCheck 33236)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33236_11303 : (List.range' 11303 5).all (neighborCheck 33236)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33236_11308 : (List.range' 11308 5).all (neighborCheck 33236)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33236 : (List.range' 33236 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33236 11297 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11297 6 10
    partners33236_11297
    (checked_append 11303 5 5 partners33236_11303 partners33236_11308)))

theorem coverRun33235 : (List.range' 33235 2).all checkCoverage=true :=
  (checked_append 33235 1 1 cornerBlock33235 cornerCoverage33236)
set_option maxRecDepth 20000 in
private theorem partners33237_6570 : (List.range' 6570 6).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6576 : (List.range' 6576 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6581 : (List.range' 6581 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6586 : (List.range' 6586 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6591 : (List.range' 6591 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6596 : (List.range' 6596 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6601 : (List.range' 6601 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6606 : (List.range' 6606 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6611 : (List.range' 6611 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6616 : (List.range' 6616 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6621 : (List.range' 6621 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6626 : (List.range' 6626 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6631 : (List.range' 6631 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6636 : (List.range' 6636 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6641 : (List.range' 6641 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6646 : (List.range' 6646 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6651 : (List.range' 6651 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6656 : (List.range' 6656 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6661 : (List.range' 6661 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6666 : (List.range' 6666 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6671 : (List.range' 6671 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6676 : (List.range' 6676 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6681 : (List.range' 6681 5).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33237_6686 : (List.range' 6686 3).all (neighborCheck 33237)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33237 : (List.range' 33237 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33237 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 6 10
          partners33237_6570
          (checked_append 6576 5 5 partners33237_6576 partners33237_6581))
        (checked_append 6586 5 10
          partners33237_6586
          (checked_append 6591 5 5 partners33237_6591 partners33237_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33237_6601
          (checked_append 6606 5 5 partners33237_6606 partners33237_6611))
        (checked_append 6616 5 10
          partners33237_6616
          (checked_append 6621 5 5 partners33237_6621 partners33237_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33237_6631
          (checked_append 6636 5 5 partners33237_6636 partners33237_6641))
        (checked_append 6646 5 10
          partners33237_6646
          (checked_append 6651 5 5 partners33237_6651 partners33237_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33237_6661
          (checked_append 6666 5 5 partners33237_6666 partners33237_6671))
        (checked_append 6676 5 8
          partners33237_6676
          (checked_append 6681 5 3 partners33237_6681 partners33237_6686))))))

theorem coverRun33237 : (List.range' 33237 1).all checkCoverage=true :=
  cornerCoverage33237
set_option maxRecDepth 20000 in
private theorem partners33238_10847 : (List.range' 10847 6).all (neighborCheck 33238)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33238_10853 : (List.range' 10853 5).all (neighborCheck 33238)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33238_10858 : (List.range' 10858 5).all (neighborCheck 33238)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33238_10863 : (List.range' 10863 2).all (neighborCheck 33238)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33238 : (List.range' 33238 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33238 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 6 5 partners33238_10847 partners33238_10853)
    (checked_append 10858 5 2 partners33238_10858 partners33238_10863)))

theorem coverRun33238 : (List.range' 33238 1).all checkCoverage=true :=
  cornerCoverage33238
set_option maxRecDepth 20000 in
private theorem partners33239_11053 : (List.range' 11053 6).all (neighborCheck 33239)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33239_11059 : (List.range' 11059 5).all (neighborCheck 33239)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33239_11064 : (List.range' 11064 1).all (neighborCheck 33239)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33239 : (List.range' 33239 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33239 11053 12 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 11053 6 6
    partners33239_11053
    (checked_append 11059 5 1 partners33239_11059 partners33239_11064)))

theorem coverRun33239 : (List.range' 33239 1).all checkCoverage=true :=
  cornerCoverage33239
theorem coverageStar61_10 (a : Nat) (lo : 33234≤a) (hi : a<33240) : checkCoverage a=true := by
  by_cases s33237 : a<33237
  ·
    by_cases s33235 : a<33235
    ·
      exact List.all_eq_true.mp coverRun33234 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33235 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33238 : a<33238
    ·
      exact List.all_eq_true.mp coverRun33237 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33239 : a<33239
      ·
        exact List.all_eq_true.mp coverRun33238 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33239 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
