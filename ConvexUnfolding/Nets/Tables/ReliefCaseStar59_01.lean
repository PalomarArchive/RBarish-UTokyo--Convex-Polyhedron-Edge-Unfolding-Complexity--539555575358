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
private theorem partners31962_6570 : (List.range' 6570 5).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6575 : (List.range' 6575 5).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6580 : (List.range' 6580 5).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6585 : (List.range' 6585 5).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6590 : (List.range' 6590 5).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6595 : (List.range' 6595 6).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6601 : (List.range' 6601 10).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6611 : (List.range' 6611 10).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6621 : (List.range' 6621 10).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6631 : (List.range' 6631 10).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6641 : (List.range' 6641 10).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6651 : (List.range' 6651 10).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6661 : (List.range' 6661 10).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6671 : (List.range' 6671 10).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31962_6681 : (List.range' 6681 8).all (neighborCheck 31962)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31962 : (List.range' 31962 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31962 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31962_6570
        (checked_append 6575 5 5 partners31962_6575 partners31962_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31962_6585 partners31962_6590)
        (checked_append 6595 6 10 partners31962_6595 partners31962_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31962_6611 partners31962_6621)
        (checked_append 6631 10 10 partners31962_6631 partners31962_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31962_6651 partners31962_6661)
        (checked_append 6671 10 8 partners31962_6671 partners31962_6681)))))

theorem coverRun31962 : (List.range' 31962 1).all checkCoverage=true :=
  cornerCoverage31962
set_option maxRecDepth 20000 in
theorem coverRun31963 : (List.range' 31963 2).all checkCoverage=true := indexed_coverage_range 31963 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31965_6570 : (List.range' 6570 5).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6575 : (List.range' 6575 5).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6580 : (List.range' 6580 5).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6585 : (List.range' 6585 5).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6590 : (List.range' 6590 5).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6595 : (List.range' 6595 6).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6601 : (List.range' 6601 10).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6611 : (List.range' 6611 10).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6621 : (List.range' 6621 10).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6631 : (List.range' 6631 10).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6641 : (List.range' 6641 10).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6651 : (List.range' 6651 10).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6661 : (List.range' 6661 10).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6671 : (List.range' 6671 10).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31965_6681 : (List.range' 6681 8).all (neighborCheck 31965)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31965 : (List.range' 31965 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31965 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31965_6570
        (checked_append 6575 5 5 partners31965_6575 partners31965_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31965_6585 partners31965_6590)
        (checked_append 6595 6 10 partners31965_6595 partners31965_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31965_6611 partners31965_6621)
        (checked_append 6631 10 10 partners31965_6631 partners31965_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31965_6651 partners31965_6661)
        (checked_append 6671 10 8 partners31965_6671 partners31965_6681)))))

theorem coverRun31965 : (List.range' 31965 1).all checkCoverage=true :=
  cornerCoverage31965
set_option maxRecDepth 20000 in
theorem coverRun31966 : (List.range' 31966 2).all checkCoverage=true := indexed_coverage_range 31966 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31968_6570 : (List.range' 6570 5).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6575 : (List.range' 6575 5).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6580 : (List.range' 6580 5).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6585 : (List.range' 6585 5).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6590 : (List.range' 6590 5).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6595 : (List.range' 6595 6).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6601 : (List.range' 6601 10).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6611 : (List.range' 6611 10).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6621 : (List.range' 6621 10).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6631 : (List.range' 6631 10).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6641 : (List.range' 6641 10).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6651 : (List.range' 6651 10).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6661 : (List.range' 6661 10).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6671 : (List.range' 6671 10).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31968_6681 : (List.range' 6681 8).all (neighborCheck 31968)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31968 : (List.range' 31968 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31968 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31968_6570
        (checked_append 6575 5 5 partners31968_6575 partners31968_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31968_6585 partners31968_6590)
        (checked_append 6595 6 10 partners31968_6595 partners31968_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31968_6611 partners31968_6621)
        (checked_append 6631 10 10 partners31968_6631 partners31968_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31968_6651 partners31968_6661)
        (checked_append 6671 10 8 partners31968_6671 partners31968_6681)))))

theorem coverRun31968 : (List.range' 31968 1).all checkCoverage=true :=
  cornerCoverage31968
set_option maxRecDepth 20000 in
theorem coverRun31969 : (List.range' 31969 2).all checkCoverage=true := indexed_coverage_range 31969 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31971_6570 : (List.range' 6570 5).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6575 : (List.range' 6575 5).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6580 : (List.range' 6580 5).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6585 : (List.range' 6585 5).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6590 : (List.range' 6590 5).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6595 : (List.range' 6595 6).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6601 : (List.range' 6601 10).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6611 : (List.range' 6611 10).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6621 : (List.range' 6621 10).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6631 : (List.range' 6631 10).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6641 : (List.range' 6641 10).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6651 : (List.range' 6651 10).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6661 : (List.range' 6661 10).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6671 : (List.range' 6671 10).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31971_6681 : (List.range' 6681 8).all (neighborCheck 31971)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31971 : (List.range' 31971 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31971 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31971_6570
        (checked_append 6575 5 5 partners31971_6575 partners31971_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31971_6585 partners31971_6590)
        (checked_append 6595 6 10 partners31971_6595 partners31971_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31971_6611 partners31971_6621)
        (checked_append 6631 10 10 partners31971_6631 partners31971_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31971_6651 partners31971_6661)
        (checked_append 6671 10 8 partners31971_6671 partners31971_6681)))))

theorem coverRun31971 : (List.range' 31971 1).all checkCoverage=true :=
  cornerCoverage31971
set_option maxRecDepth 20000 in
theorem coverRun31972 : (List.range' 31972 2).all checkCoverage=true := indexed_coverage_range 31972 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar59_1 (a : Nat) (lo : 31962≤a) (hi : a<31974) : checkCoverage a=true := by
  by_cases s31968 : a<31968
  ·
    by_cases s31965 : a<31965
    ·
      by_cases s31963 : a<31963
      ·
        exact List.all_eq_true.mp coverRun31962 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31963 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31966 : a<31966
      ·
        exact List.all_eq_true.mp coverRun31965 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31971 : a<31971
    ·
      by_cases s31969 : a<31969
      ·
        exact List.all_eq_true.mp coverRun31968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31969 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31972 : a<31972
      ·
        exact List.all_eq_true.mp coverRun31971 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun31972 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
