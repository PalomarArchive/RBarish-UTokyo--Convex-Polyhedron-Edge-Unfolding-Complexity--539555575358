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
private theorem partners33663_6570 : (List.range' 6570 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6575 : (List.range' 6575 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6580 : (List.range' 6580 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6585 : (List.range' 6585 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6590 : (List.range' 6590 6).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6596 : (List.range' 6596 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6601 : (List.range' 6601 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6606 : (List.range' 6606 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6611 : (List.range' 6611 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6616 : (List.range' 6616 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6621 : (List.range' 6621 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6626 : (List.range' 6626 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6631 : (List.range' 6631 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6636 : (List.range' 6636 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6641 : (List.range' 6641 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6646 : (List.range' 6646 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6651 : (List.range' 6651 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6656 : (List.range' 6656 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6661 : (List.range' 6661 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6666 : (List.range' 6666 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6671 : (List.range' 6671 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6676 : (List.range' 6676 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6681 : (List.range' 6681 5).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33663_6686 : (List.range' 6686 3).all (neighborCheck 33663)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33663 : (List.range' 33663 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33663 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33663_6570
          (checked_append 6575 5 5 partners33663_6575 partners33663_6580))
        (checked_append 6585 5 11
          partners33663_6585
          (checked_append 6590 6 5 partners33663_6590 partners33663_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33663_6601
          (checked_append 6606 5 5 partners33663_6606 partners33663_6611))
        (checked_append 6616 5 10
          partners33663_6616
          (checked_append 6621 5 5 partners33663_6621 partners33663_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33663_6631
          (checked_append 6636 5 5 partners33663_6636 partners33663_6641))
        (checked_append 6646 5 10
          partners33663_6646
          (checked_append 6651 5 5 partners33663_6651 partners33663_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33663_6661
          (checked_append 6666 5 5 partners33663_6666 partners33663_6671))
        (checked_append 6676 5 8
          partners33663_6676
          (checked_append 6681 5 3 partners33663_6681 partners33663_6686))))))

theorem coverRun33663 : (List.range' 33663 1).all checkCoverage=true :=
  cornerCoverage33663
set_option maxRecDepth 20000 in
private theorem partners33664_6989 : (List.range' 6989 6).all (neighborCheck 33664)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33664_6995 : (List.range' 6995 5).all (neighborCheck 33664)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33664_7000 : (List.range' 7000 5).all (neighborCheck 33664)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33664_7005 : (List.range' 7005 5).all (neighborCheck 33664)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33664 : (List.range' 33664 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33664 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 6 5 partners33664_6989 partners33664_6995)
    (checked_append 7000 5 5 partners33664_7000 partners33664_7005)))

theorem coverRun33664 : (List.range' 33664 1).all checkCoverage=true :=
  cornerCoverage33664
set_option maxRecDepth 20000 in
private theorem partners33665_7692 : (List.range' 7692 6).all (neighborCheck 33665)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33665_7698 : (List.range' 7698 5).all (neighborCheck 33665)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33665_7703 : (List.range' 7703 5).all (neighborCheck 33665)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33665 : (List.range' 33665 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33665 7692 16 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 7692 6 10
    partners33665_7692
    (checked_append 7698 5 5 partners33665_7698 partners33665_7703)))

theorem coverRun33665 : (List.range' 33665 1).all checkCoverage=true :=
  cornerCoverage33665
set_option maxRecDepth 20000 in
private theorem partners33666_6570 : (List.range' 6570 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6575 : (List.range' 6575 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6580 : (List.range' 6580 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6585 : (List.range' 6585 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6590 : (List.range' 6590 6).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6596 : (List.range' 6596 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6601 : (List.range' 6601 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6606 : (List.range' 6606 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6611 : (List.range' 6611 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6616 : (List.range' 6616 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6621 : (List.range' 6621 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6626 : (List.range' 6626 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6631 : (List.range' 6631 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6636 : (List.range' 6636 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6641 : (List.range' 6641 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6646 : (List.range' 6646 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6651 : (List.range' 6651 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6656 : (List.range' 6656 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6661 : (List.range' 6661 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6666 : (List.range' 6666 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6671 : (List.range' 6671 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6676 : (List.range' 6676 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6681 : (List.range' 6681 5).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33666_6686 : (List.range' 6686 3).all (neighborCheck 33666)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33666 : (List.range' 33666 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33666 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 61 58
    (checked_append 6570 31 30
      (checked_append 6570 15 16
        (checked_append 6570 5 10
          partners33666_6570
          (checked_append 6575 5 5 partners33666_6575 partners33666_6580))
        (checked_append 6585 5 11
          partners33666_6585
          (checked_append 6590 6 5 partners33666_6590 partners33666_6596)))
      (checked_append 6601 15 15
        (checked_append 6601 5 10
          partners33666_6601
          (checked_append 6606 5 5 partners33666_6606 partners33666_6611))
        (checked_append 6616 5 10
          partners33666_6616
          (checked_append 6621 5 5 partners33666_6621 partners33666_6626))))
    (checked_append 6631 30 28
      (checked_append 6631 15 15
        (checked_append 6631 5 10
          partners33666_6631
          (checked_append 6636 5 5 partners33666_6636 partners33666_6641))
        (checked_append 6646 5 10
          partners33666_6646
          (checked_append 6651 5 5 partners33666_6651 partners33666_6656)))
      (checked_append 6661 15 13
        (checked_append 6661 5 10
          partners33666_6661
          (checked_append 6666 5 5 partners33666_6666 partners33666_6671))
        (checked_append 6676 5 8
          partners33666_6676
          (checked_append 6681 5 3 partners33666_6681 partners33666_6686))))))

theorem coverRun33666 : (List.range' 33666 1).all checkCoverage=true :=
  cornerCoverage33666
set_option maxRecDepth 20000 in
private theorem cornerBlock33667 : (List.range' 33667 1).all checkCoverage=true := indexed_coverage_range 33667 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33668_6989 : (List.range' 6989 6).all (neighborCheck 33668)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33668_6995 : (List.range' 6995 5).all (neighborCheck 33668)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33668_7000 : (List.range' 7000 5).all (neighborCheck 33668)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33668_7005 : (List.range' 7005 5).all (neighborCheck 33668)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33668 : (List.range' 33668 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33668 6989 21 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6989 11 10
    (checked_append 6989 6 5 partners33668_6989 partners33668_6995)
    (checked_append 7000 5 5 partners33668_7000 partners33668_7005)))

theorem coverRun33667 : (List.range' 33667 2).all checkCoverage=true :=
  (checked_append 33667 1 1 cornerBlock33667 cornerCoverage33668)
theorem coverageStar62_8 (a : Nat) (lo : 33663≤a) (hi : a<33669) : checkCoverage a=true := by
  by_cases s33665 : a<33665
  ·
    by_cases s33664 : a<33664
    ·
      exact List.all_eq_true.mp coverRun33663 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp coverRun33664 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33666 : a<33666
    ·
      exact List.all_eq_true.mp coverRun33665 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33667 : a<33667
      ·
        exact List.all_eq_true.mp coverRun33666 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun33667 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
