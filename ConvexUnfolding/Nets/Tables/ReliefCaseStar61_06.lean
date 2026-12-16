module
public import ConvexUnfolding.Nets.Tables.ReliefLookupPair
public import ConvexUnfolding.Nets.Tables.ReliefCoverageNeighbor
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
private theorem partners33194_6570 : (List.range' 6570 6).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6576 : (List.range' 6576 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6581 : (List.range' 6581 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6586 : (List.range' 6586 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6591 : (List.range' 6591 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6596 : (List.range' 6596 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6601 : (List.range' 6601 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6606 : (List.range' 6606 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6611 : (List.range' 6611 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6616 : (List.range' 6616 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6621 : (List.range' 6621 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6626 : (List.range' 6626 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6631 : (List.range' 6631 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6636 : (List.range' 6636 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6641 : (List.range' 6641 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6646 : (List.range' 6646 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6651 : (List.range' 6651 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6656 : (List.range' 6656 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6661 : (List.range' 6661 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6666 : (List.range' 6666 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6671 : (List.range' 6671 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6676 : (List.range' 6676 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6681 : (List.range' 6681 5).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33194_6686 : (List.range' 6686 3).all (neighborCheck 33194)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33194 : (List.range' 33194 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33194 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 16 15
        (checked_append 6570 6 10
          partners33194_6570
          (checked_append 6576 5 5 partners33194_6576 partners33194_6581))
        (checked_append 6586 5 10
          partners33194_6586
          (checked_append 6591 5 5 partners33194_6591 partners33194_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33194_6601
          (checked_append 6606 5 5 partners33194_6606 partners33194_6611))
        (checked_append 6616 5 10
          partners33194_6616
          (checked_append 6621 5 5 partners33194_6621 partners33194_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33194_6631
          (checked_append 6636 5 5 partners33194_6636 partners33194_6641))
        (checked_append 6646 5 10
          partners33194_6646
          (checked_append 6651 5 5 partners33194_6651 partners33194_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33194_6661
          (checked_append 6666 5 5 partners33194_6666 partners33194_6671))
        (checked_append 6676 5 8
          partners33194_6676
          (checked_append 6681 5 3 partners33194_6681 partners33194_6686))))))

theorem coverRun33194 : (List.range' 33194 1).all checkCoverage=true :=
  cornerCoverage33194
set_option maxRecDepth 20000 in
private theorem partners33195_12827 : (List.range' 12827 6).all (neighborCheck 33195)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33195_12833 : (List.range' 12833 5).all (neighborCheck 33195)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33195_12838 : (List.range' 12838 5).all (neighborCheck 33195)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33195_12843 : (List.range' 12843 5).all (neighborCheck 33195)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33195_12848 : (List.range' 12848 1).all (neighborCheck 33195)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33195 : (List.range' 33195 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33195 12827 22 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12827 11 11
    (checked_append 12827 6 5 partners33195_12827 partners33195_12833)
    (checked_append 12838 5 6
      partners33195_12838
      (checked_append 12843 5 1 partners33195_12843 partners33195_12848))))

theorem coverRun33195 : (List.range' 33195 1).all checkCoverage=true :=
  cornerCoverage33195
set_option maxRecDepth 20000 in
private theorem partners33196_17365 : (List.range' 17365 6).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17371 : (List.range' 17371 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17376 : (List.range' 17376 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17381 : (List.range' 17381 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17386 : (List.range' 17386 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17391 : (List.range' 17391 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17396 : (List.range' 17396 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17401 : (List.range' 17401 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17406 : (List.range' 17406 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17411 : (List.range' 17411 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17416 : (List.range' 17416 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17421 : (List.range' 17421 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17426 : (List.range' 17426 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17431 : (List.range' 17431 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17436 : (List.range' 17436 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17441 : (List.range' 17441 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17446 : (List.range' 17446 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17451 : (List.range' 17451 5).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33196_17456 : (List.range' 17456 4).all (neighborCheck 33196)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33196 : (List.range' 33196 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33196 17365 95 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 17365 46 49
    (checked_append 17365 21 25
      (checked_append 17365 11 10
        (checked_append 17365 6 5 partners33196_17365 partners33196_17371)
        (checked_append 17376 5 5 partners33196_17376 partners33196_17381))
      (checked_append 17386 10 15
        (checked_append 17386 5 5 partners33196_17386 partners33196_17391)
        (checked_append 17396 5 10
          partners33196_17396
          (checked_append 17401 5 5 partners33196_17401 partners33196_17406))))
    (checked_append 17411 25 24
      (checked_append 17411 10 15
        (checked_append 17411 5 5 partners33196_17411 partners33196_17416)
        (checked_append 17421 5 10
          partners33196_17421
          (checked_append 17426 5 5 partners33196_17426 partners33196_17431)))
      (checked_append 17436 10 14
        (checked_append 17436 5 5 partners33196_17436 partners33196_17441)
        (checked_append 17446 5 9
          partners33196_17446
          (checked_append 17451 5 4 partners33196_17451 partners33196_17456))))))

theorem coverRun33196 : (List.range' 33196 1).all checkCoverage=true :=
  cornerCoverage33196
set_option maxRecDepth 20000 in
theorem coverRun33197 : (List.range' 33197 1).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
theorem coverageStar61_6 (a : Nat) (lo : 33194≤a) (hi : a<33198) : checkCoverage a=true := by
  by_cases s33196 : a<33196
  ·
    by_cases s33195 : a<33195
    ·
      exact List.all_eq_true.mp coverRun33194 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33195 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33197 : a<33197
    ·
      exact List.all_eq_true.mp coverRun33196 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33197 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
