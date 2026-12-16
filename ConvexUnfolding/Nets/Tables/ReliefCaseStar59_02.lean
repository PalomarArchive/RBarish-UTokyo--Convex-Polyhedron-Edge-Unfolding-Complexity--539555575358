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
private theorem partners31974_6570 : (List.range' 6570 5).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6575 : (List.range' 6575 5).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6580 : (List.range' 6580 5).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6585 : (List.range' 6585 5).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6590 : (List.range' 6590 5).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6595 : (List.range' 6595 6).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6601 : (List.range' 6601 10).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6611 : (List.range' 6611 10).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6621 : (List.range' 6621 10).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6631 : (List.range' 6631 10).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6641 : (List.range' 6641 10).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6651 : (List.range' 6651 10).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6661 : (List.range' 6661 10).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6671 : (List.range' 6671 10).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31974_6681 : (List.range' 6681 8).all (neighborCheck 31974)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31974 : (List.range' 31974 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31974 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31974_6570
        (checked_append 6575 5 5 partners31974_6575 partners31974_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31974_6585 partners31974_6590)
        (checked_append 6595 6 10 partners31974_6595 partners31974_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31974_6611 partners31974_6621)
        (checked_append 6631 10 10 partners31974_6631 partners31974_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31974_6651 partners31974_6661)
        (checked_append 6671 10 8 partners31974_6671 partners31974_6681)))))

theorem coverRun31974 : (List.range' 31974 1).all checkCoverage=true :=
  cornerCoverage31974
set_option maxRecDepth 20000 in
theorem coverRun31975 : (List.range' 31975 2).all checkCoverage=true := indexed_coverage_range 31975 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31977_6570 : (List.range' 6570 5).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6575 : (List.range' 6575 5).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6580 : (List.range' 6580 5).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6585 : (List.range' 6585 5).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6590 : (List.range' 6590 5).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6595 : (List.range' 6595 6).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6601 : (List.range' 6601 10).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6611 : (List.range' 6611 10).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6621 : (List.range' 6621 10).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6631 : (List.range' 6631 10).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6641 : (List.range' 6641 10).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6651 : (List.range' 6651 10).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6661 : (List.range' 6661 10).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6671 : (List.range' 6671 10).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31977_6681 : (List.range' 6681 8).all (neighborCheck 31977)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31977 : (List.range' 31977 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31977 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31977_6570
        (checked_append 6575 5 5 partners31977_6575 partners31977_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31977_6585 partners31977_6590)
        (checked_append 6595 6 10 partners31977_6595 partners31977_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31977_6611 partners31977_6621)
        (checked_append 6631 10 10 partners31977_6631 partners31977_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31977_6651 partners31977_6661)
        (checked_append 6671 10 8 partners31977_6671 partners31977_6681)))))

theorem coverRun31977 : (List.range' 31977 1).all checkCoverage=true :=
  cornerCoverage31977
set_option maxRecDepth 20000 in
theorem coverRun31978 : (List.range' 31978 2).all checkCoverage=true := indexed_coverage_range 31978 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31980_6570 : (List.range' 6570 5).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6575 : (List.range' 6575 5).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6580 : (List.range' 6580 5).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6585 : (List.range' 6585 5).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6590 : (List.range' 6590 5).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6595 : (List.range' 6595 6).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6601 : (List.range' 6601 10).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6611 : (List.range' 6611 10).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6621 : (List.range' 6621 10).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6631 : (List.range' 6631 10).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6641 : (List.range' 6641 10).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6651 : (List.range' 6651 10).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6661 : (List.range' 6661 10).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6671 : (List.range' 6671 10).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31980_6681 : (List.range' 6681 8).all (neighborCheck 31980)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31980 : (List.range' 31980 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31980 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31980_6570
        (checked_append 6575 5 5 partners31980_6575 partners31980_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31980_6585 partners31980_6590)
        (checked_append 6595 6 10 partners31980_6595 partners31980_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31980_6611 partners31980_6621)
        (checked_append 6631 10 10 partners31980_6631 partners31980_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31980_6651 partners31980_6661)
        (checked_append 6671 10 8 partners31980_6671 partners31980_6681)))))

theorem coverRun31980 : (List.range' 31980 1).all checkCoverage=true :=
  cornerCoverage31980
set_option maxRecDepth 20000 in
theorem coverRun31981 : (List.range' 31981 2).all checkCoverage=true := indexed_coverage_range 31981 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31983_6570 : (List.range' 6570 5).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6575 : (List.range' 6575 5).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6580 : (List.range' 6580 5).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6585 : (List.range' 6585 5).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6590 : (List.range' 6590 5).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6595 : (List.range' 6595 6).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6601 : (List.range' 6601 10).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6611 : (List.range' 6611 10).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6621 : (List.range' 6621 10).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6631 : (List.range' 6631 10).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6641 : (List.range' 6641 10).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6651 : (List.range' 6651 10).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6661 : (List.range' 6661 10).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6671 : (List.range' 6671 10).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31983_6681 : (List.range' 6681 8).all (neighborCheck 31983)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31983 : (List.range' 31983 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31983 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31983_6570
        (checked_append 6575 5 5 partners31983_6575 partners31983_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31983_6585 partners31983_6590)
        (checked_append 6595 6 10 partners31983_6595 partners31983_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31983_6611 partners31983_6621)
        (checked_append 6631 10 10 partners31983_6631 partners31983_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31983_6651 partners31983_6661)
        (checked_append 6671 10 8 partners31983_6671 partners31983_6681)))))

theorem coverRun31983 : (List.range' 31983 1).all checkCoverage=true :=
  cornerCoverage31983
set_option maxRecDepth 20000 in
theorem coverRun31984 : (List.range' 31984 2).all checkCoverage=true := indexed_coverage_range 31984 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar59_2 (a : Nat) (lo : 31974≤a) (hi : a<31986) : checkCoverage a=true := by
  by_cases s31980 : a<31980
  ·
    by_cases s31977 : a<31977
    ·
      by_cases s31975 : a<31975
      ·
        exact List.all_eq_true.mp coverRun31974 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31975 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31978 : a<31978
      ·
        exact List.all_eq_true.mp coverRun31977 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31978 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31983 : a<31983
    ·
      by_cases s31981 : a<31981
      ·
        exact List.all_eq_true.mp coverRun31980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31981 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31984 : a<31984
      ·
        exact List.all_eq_true.mp coverRun31983 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
