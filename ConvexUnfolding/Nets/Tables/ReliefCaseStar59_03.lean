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
private theorem partners31986_6570 : (List.range' 6570 5).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6575 : (List.range' 6575 5).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6580 : (List.range' 6580 5).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6585 : (List.range' 6585 5).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6590 : (List.range' 6590 5).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6595 : (List.range' 6595 6).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6601 : (List.range' 6601 10).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6611 : (List.range' 6611 10).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6621 : (List.range' 6621 10).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6631 : (List.range' 6631 10).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6641 : (List.range' 6641 10).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6651 : (List.range' 6651 10).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6661 : (List.range' 6661 10).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6671 : (List.range' 6671 10).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31986_6681 : (List.range' 6681 8).all (neighborCheck 31986)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31986 : (List.range' 31986 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31986 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31986_6570
        (checked_append 6575 5 5 partners31986_6575 partners31986_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31986_6585 partners31986_6590)
        (checked_append 6595 6 10 partners31986_6595 partners31986_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31986_6611 partners31986_6621)
        (checked_append 6631 10 10 partners31986_6631 partners31986_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31986_6651 partners31986_6661)
        (checked_append 6671 10 8 partners31986_6671 partners31986_6681)))))

theorem coverRun31986 : (List.range' 31986 1).all checkCoverage=true :=
  cornerCoverage31986
set_option maxRecDepth 20000 in
theorem coverRun31987 : (List.range' 31987 2).all checkCoverage=true := indexed_coverage_range 31987 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31989_6570 : (List.range' 6570 5).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6575 : (List.range' 6575 5).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6580 : (List.range' 6580 5).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6585 : (List.range' 6585 5).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6590 : (List.range' 6590 5).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6595 : (List.range' 6595 6).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6601 : (List.range' 6601 10).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6611 : (List.range' 6611 10).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6621 : (List.range' 6621 10).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6631 : (List.range' 6631 10).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6641 : (List.range' 6641 10).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6651 : (List.range' 6651 10).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6661 : (List.range' 6661 10).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6671 : (List.range' 6671 10).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31989_6681 : (List.range' 6681 8).all (neighborCheck 31989)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31989 : (List.range' 31989 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31989 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31989_6570
        (checked_append 6575 5 5 partners31989_6575 partners31989_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31989_6585 partners31989_6590)
        (checked_append 6595 6 10 partners31989_6595 partners31989_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31989_6611 partners31989_6621)
        (checked_append 6631 10 10 partners31989_6631 partners31989_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31989_6651 partners31989_6661)
        (checked_append 6671 10 8 partners31989_6671 partners31989_6681)))))

theorem coverRun31989 : (List.range' 31989 1).all checkCoverage=true :=
  cornerCoverage31989
set_option maxRecDepth 20000 in
theorem coverRun31990 : (List.range' 31990 2).all checkCoverage=true := indexed_coverage_range 31990 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31992_6570 : (List.range' 6570 5).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6575 : (List.range' 6575 5).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6580 : (List.range' 6580 5).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6585 : (List.range' 6585 5).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6590 : (List.range' 6590 5).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6595 : (List.range' 6595 6).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6601 : (List.range' 6601 10).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6611 : (List.range' 6611 10).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6621 : (List.range' 6621 10).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6631 : (List.range' 6631 10).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6641 : (List.range' 6641 10).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6651 : (List.range' 6651 10).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6661 : (List.range' 6661 10).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6671 : (List.range' 6671 10).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31992_6681 : (List.range' 6681 8).all (neighborCheck 31992)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31992 : (List.range' 31992 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31992 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31992_6570
        (checked_append 6575 5 5 partners31992_6575 partners31992_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31992_6585 partners31992_6590)
        (checked_append 6595 6 10 partners31992_6595 partners31992_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31992_6611 partners31992_6621)
        (checked_append 6631 10 10 partners31992_6631 partners31992_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31992_6651 partners31992_6661)
        (checked_append 6671 10 8 partners31992_6671 partners31992_6681)))))

theorem coverRun31992 : (List.range' 31992 1).all checkCoverage=true :=
  cornerCoverage31992
set_option maxRecDepth 20000 in
theorem coverRun31993 : (List.range' 31993 2).all checkCoverage=true := indexed_coverage_range 31993 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31995_6570 : (List.range' 6570 5).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6575 : (List.range' 6575 5).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6580 : (List.range' 6580 5).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6585 : (List.range' 6585 5).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6590 : (List.range' 6590 5).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6595 : (List.range' 6595 6).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6601 : (List.range' 6601 10).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6611 : (List.range' 6611 10).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6621 : (List.range' 6621 10).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6631 : (List.range' 6631 10).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6641 : (List.range' 6641 10).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6651 : (List.range' 6651 10).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6661 : (List.range' 6661 10).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6671 : (List.range' 6671 10).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31995_6681 : (List.range' 6681 8).all (neighborCheck 31995)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31995 : (List.range' 31995 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31995 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31995_6570
        (checked_append 6575 5 5 partners31995_6575 partners31995_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31995_6585 partners31995_6590)
        (checked_append 6595 6 10 partners31995_6595 partners31995_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31995_6611 partners31995_6621)
        (checked_append 6631 10 10 partners31995_6631 partners31995_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31995_6651 partners31995_6661)
        (checked_append 6671 10 8 partners31995_6671 partners31995_6681)))))

theorem coverRun31995 : (List.range' 31995 1).all checkCoverage=true :=
  cornerCoverage31995
set_option maxRecDepth 20000 in
theorem coverRun31996 : (List.range' 31996 2).all checkCoverage=true := indexed_coverage_range 31996 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar59_3 (a : Nat) (lo : 31986≤a) (hi : a<31998) : checkCoverage a=true := by
  by_cases s31992 : a<31992
  ·
    by_cases s31989 : a<31989
    ·
      by_cases s31987 : a<31987
      ·
        exact List.all_eq_true.mp coverRun31986 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31987 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31990 : a<31990
      ·
        exact List.all_eq_true.mp coverRun31989 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31995 : a<31995
    ·
      by_cases s31993 : a<31993
      ·
        exact List.all_eq_true.mp coverRun31992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31993 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31996 : a<31996
      ·
        exact List.all_eq_true.mp coverRun31995 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31996 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
