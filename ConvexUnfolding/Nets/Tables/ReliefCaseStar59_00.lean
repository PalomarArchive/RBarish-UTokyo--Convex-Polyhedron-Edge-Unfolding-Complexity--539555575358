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
theorem coverRun31860 : (List.range' 31860 16).all checkCoverage=true := indexed_coverage_range 31860 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31876 : (List.range' 31876 16).all checkCoverage=true := indexed_coverage_range 31876 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31892 : (List.range' 31892 16).all checkCoverage=true := indexed_coverage_range 31892 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31908 : (List.range' 31908 16).all checkCoverage=true := indexed_coverage_range 31908 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31924 : (List.range' 31924 13).all checkCoverage=true := indexed_coverage_range 31924 13 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31937_6570 : (List.range' 6570 5).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6575 : (List.range' 6575 5).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6580 : (List.range' 6580 5).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6585 : (List.range' 6585 5).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6590 : (List.range' 6590 5).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6595 : (List.range' 6595 6).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6601 : (List.range' 6601 10).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6611 : (List.range' 6611 10).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6621 : (List.range' 6621 10).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6631 : (List.range' 6631 10).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6641 : (List.range' 6641 10).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6651 : (List.range' 6651 10).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6661 : (List.range' 6661 10).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6671 : (List.range' 6671 10).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31937_6681 : (List.range' 6681 8).all (neighborCheck 31937)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31937 : (List.range' 31937 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31937 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31937_6570
        (checked_append 6575 5 5 partners31937_6575 partners31937_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31937_6585 partners31937_6590)
        (checked_append 6595 6 10 partners31937_6595 partners31937_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31937_6611 partners31937_6621)
        (checked_append 6631 10 10 partners31937_6631 partners31937_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31937_6651 partners31937_6661)
        (checked_append 6671 10 8 partners31937_6671 partners31937_6681)))))

theorem coverRun31937 : (List.range' 31937 1).all checkCoverage=true :=
  cornerCoverage31937
set_option maxRecDepth 20000 in
theorem coverRun31938 : (List.range' 31938 1).all checkCoverage=true := indexed_coverage_range 31938 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31939_6467 : (List.range' 6467 5).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6472 : (List.range' 6472 5).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6477 : (List.range' 6477 5).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6482 : (List.range' 6482 5).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6487 : (List.range' 6487 5).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6492 : (List.range' 6492 5).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6497 : (List.range' 6497 7).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6504 : (List.range' 6504 10).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6514 : (List.range' 6514 10).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6524 : (List.range' 6524 10).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6534 : (List.range' 6534 10).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6544 : (List.range' 6544 10).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6554 : (List.range' 6554 10).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31939_6564 : (List.range' 6564 6).all (neighborCheck 31939)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31939 : (List.range' 31939 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31939 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners31939_6467
        (checked_append 6472 5 5 partners31939_6472 partners31939_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners31939_6482 partners31939_6487)
        (checked_append 6492 5 7 partners31939_6492 partners31939_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners31939_6504
        (checked_append 6514 10 10 partners31939_6514 partners31939_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners31939_6534 partners31939_6544)
        (checked_append 6554 10 6 partners31939_6554 partners31939_6564)))))

theorem coverRun31939 : (List.range' 31939 1).all checkCoverage=true :=
  cornerCoverage31939
set_option maxRecDepth 20000 in
theorem coverRun31940 : (List.range' 31940 16).all checkCoverage=true := indexed_coverage_range 31940 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun31956 : (List.range' 31956 3).all checkCoverage=true := indexed_coverage_range 31956 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31959_6570 : (List.range' 6570 5).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6575 : (List.range' 6575 5).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6580 : (List.range' 6580 5).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6585 : (List.range' 6585 5).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6590 : (List.range' 6590 5).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6595 : (List.range' 6595 6).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6601 : (List.range' 6601 10).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6611 : (List.range' 6611 10).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6621 : (List.range' 6621 10).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6631 : (List.range' 6631 10).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6641 : (List.range' 6641 10).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6651 : (List.range' 6651 10).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6661 : (List.range' 6661 10).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6671 : (List.range' 6671 10).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31959_6681 : (List.range' 6681 8).all (neighborCheck 31959)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31959 : (List.range' 31959 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31959 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 41 78
    (checked_append 6570 15 26
      (checked_append 6570 5 10
        partners31959_6570
        (checked_append 6575 5 5 partners31959_6575 partners31959_6580))
      (checked_append 6585 10 16
        (checked_append 6585 5 5 partners31959_6585 partners31959_6590)
        (checked_append 6595 6 10 partners31959_6595 partners31959_6601)))
    (checked_append 6611 40 38
      (checked_append 6611 20 20
        (checked_append 6611 10 10 partners31959_6611 partners31959_6621)
        (checked_append 6631 10 10 partners31959_6631 partners31959_6641))
      (checked_append 6651 20 18
        (checked_append 6651 10 10 partners31959_6651 partners31959_6661)
        (checked_append 6671 10 8 partners31959_6671 partners31959_6681)))))

theorem coverRun31959 : (List.range' 31959 1).all checkCoverage=true :=
  cornerCoverage31959
set_option maxRecDepth 20000 in
theorem coverRun31960 : (List.range' 31960 1).all checkCoverage=true := indexed_coverage_range 31960 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners31961_6467 : (List.range' 6467 5).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6472 : (List.range' 6472 5).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6477 : (List.range' 6477 5).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6482 : (List.range' 6482 5).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6487 : (List.range' 6487 5).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6492 : (List.range' 6492 5).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6497 : (List.range' 6497 7).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6504 : (List.range' 6504 10).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6514 : (List.range' 6514 10).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6524 : (List.range' 6524 10).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6534 : (List.range' 6534 10).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6544 : (List.range' 6544 10).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6554 : (List.range' 6554 10).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners31961_6564 : (List.range' 6564 6).all (neighborCheck 31961)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage31961 : (List.range' 31961 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 31961 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners31961_6467
        (checked_append 6472 5 5 partners31961_6472 partners31961_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners31961_6482 partners31961_6487)
        (checked_append 6492 5 7 partners31961_6492 partners31961_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners31961_6504
        (checked_append 6514 10 10 partners31961_6514 partners31961_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners31961_6534 partners31961_6544)
        (checked_append 6554 10 6 partners31961_6554 partners31961_6564)))))

theorem coverRun31961 : (List.range' 31961 1).all checkCoverage=true :=
  cornerCoverage31961
theorem coverageStar59_0 (a : Nat) (lo : 31860≤a) (hi : a<31962) : checkCoverage a=true := by
  by_cases s31938 : a<31938
  ·
    by_cases s31908 : a<31908
    ·
      by_cases s31876 : a<31876
      ·
        exact List.all_eq_true.mp coverRun31860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31892 : a<31892
        ·
          exact List.all_eq_true.mp coverRun31876 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31892 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31924 : a<31924
      ·
        exact List.all_eq_true.mp coverRun31908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31937 : a<31937
        ·
          exact List.all_eq_true.mp coverRun31924 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31937 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31956 : a<31956
    ·
      by_cases s31939 : a<31939
      ·
        exact List.all_eq_true.mp coverRun31938 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31940 : a<31940
        ·
          exact List.all_eq_true.mp coverRun31939 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31960 : a<31960
      ·
        by_cases s31959 : a<31959
        ·
          exact List.all_eq_true.mp coverRun31956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31959 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31961 : a<31961
        ·
          exact List.all_eq_true.mp coverRun31960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun31961 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
