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
private theorem partners33246_6570 : (List.range' 6570 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6575 : (List.range' 6575 6).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6581 : (List.range' 6581 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6586 : (List.range' 6586 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6591 : (List.range' 6591 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6596 : (List.range' 6596 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6601 : (List.range' 6601 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6606 : (List.range' 6606 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6611 : (List.range' 6611 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6616 : (List.range' 6616 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6621 : (List.range' 6621 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6626 : (List.range' 6626 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6631 : (List.range' 6631 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6636 : (List.range' 6636 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6641 : (List.range' 6641 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6646 : (List.range' 6646 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6651 : (List.range' 6651 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6656 : (List.range' 6656 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6661 : (List.range' 6661 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6666 : (List.range' 6666 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6671 : (List.range' 6671 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6676 : (List.range' 6676 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6681 : (List.range' 6681 5).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33246_6686 : (List.range' 6686 3).all (neighborCheck 33246)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33246 : (List.range' 33246 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33246 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 5 11
          partners33246_6570
          (checked_append 6575 6 5 partners33246_6575 partners33246_6581))
        (checked_append 6586 5 10
          partners33246_6586
          (checked_append 6591 5 5 partners33246_6591 partners33246_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33246_6601
          (checked_append 6606 5 5 partners33246_6606 partners33246_6611))
        (checked_append 6616 5 10
          partners33246_6616
          (checked_append 6621 5 5 partners33246_6621 partners33246_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33246_6631
          (checked_append 6636 5 5 partners33246_6636 partners33246_6641))
        (checked_append 6646 5 10
          partners33246_6646
          (checked_append 6651 5 5 partners33246_6651 partners33246_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33246_6661
          (checked_append 6666 5 5 partners33246_6666 partners33246_6671))
        (checked_append 6676 5 8
          partners33246_6676
          (checked_append 6681 5 3 partners33246_6681 partners33246_6686))))))

theorem coverRun33246 : (List.range' 33246 1).all checkCoverage=true :=
  cornerCoverage33246
set_option maxRecDepth 20000 in
private theorem cornerBlock33247 : (List.range' 33247 1).all checkCoverage=true := indexed_coverage_range 33247 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33248_10847 : (List.range' 10847 6).all (neighborCheck 33248)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33248_10853 : (List.range' 10853 5).all (neighborCheck 33248)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33248_10858 : (List.range' 10858 5).all (neighborCheck 33248)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33248_10863 : (List.range' 10863 2).all (neighborCheck 33248)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33248 : (List.range' 33248 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33248 10847 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 10847 11 7
    (checked_append 10847 6 5 partners33248_10847 partners33248_10853)
    (checked_append 10858 5 2 partners33248_10858 partners33248_10863)))

theorem coverRun33247 : (List.range' 33247 2).all checkCoverage=true :=
  (checked_append 33247 1 1 cornerBlock33247 cornerCoverage33248)
set_option maxRecDepth 20000 in
private theorem partners33249_6570 : (List.range' 6570 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6575 : (List.range' 6575 6).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6581 : (List.range' 6581 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6586 : (List.range' 6586 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6591 : (List.range' 6591 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6596 : (List.range' 6596 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6601 : (List.range' 6601 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6606 : (List.range' 6606 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6611 : (List.range' 6611 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6616 : (List.range' 6616 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6621 : (List.range' 6621 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6626 : (List.range' 6626 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6631 : (List.range' 6631 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6636 : (List.range' 6636 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6641 : (List.range' 6641 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6646 : (List.range' 6646 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6651 : (List.range' 6651 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6656 : (List.range' 6656 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6661 : (List.range' 6661 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6666 : (List.range' 6666 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6671 : (List.range' 6671 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6676 : (List.range' 6676 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6681 : (List.range' 6681 5).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33249_6686 : (List.range' 6686 3).all (neighborCheck 33249)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33249 : (List.range' 33249 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33249 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 5 11
          partners33249_6570
          (checked_append 6575 6 5 partners33249_6575 partners33249_6581))
        (checked_append 6586 5 10
          partners33249_6586
          (checked_append 6591 5 5 partners33249_6591 partners33249_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33249_6601
          (checked_append 6606 5 5 partners33249_6606 partners33249_6611))
        (checked_append 6616 5 10
          partners33249_6616
          (checked_append 6621 5 5 partners33249_6621 partners33249_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33249_6631
          (checked_append 6636 5 5 partners33249_6636 partners33249_6641))
        (checked_append 6646 5 10
          partners33249_6646
          (checked_append 6651 5 5 partners33249_6651 partners33249_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33249_6661
          (checked_append 6666 5 5 partners33249_6666 partners33249_6671))
        (checked_append 6676 5 8
          partners33249_6676
          (checked_append 6681 5 3 partners33249_6681 partners33249_6686))))))

theorem coverRun33249 : (List.range' 33249 1).all checkCoverage=true :=
  cornerCoverage33249
set_option maxRecDepth 20000 in
theorem coverRun33250 : (List.range' 33250 2).all checkCoverage=true := indexed_coverage_range 33250 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar61_12 (a : Nat) (lo : 33246≤a) (hi : a<33252) : checkCoverage a=true := by
  by_cases s33249 : a<33249
  ·
    by_cases s33247 : a<33247
    ·
      exact List.all_eq_true.mp coverRun33246 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33247 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33250 : a<33250
    ·
      exact List.all_eq_true.mp coverRun33249 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
