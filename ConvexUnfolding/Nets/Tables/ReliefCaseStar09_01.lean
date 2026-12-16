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
theorem coverRun5040 : (List.range' 5040 3).all checkCoverage=true := indexed_coverage_range 5040 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5043_6467 : (List.range' 6467 5).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6472 : (List.range' 6472 5).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6477 : (List.range' 6477 5).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6482 : (List.range' 6482 5).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6487 : (List.range' 6487 5).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6492 : (List.range' 6492 5).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6497 : (List.range' 6497 8).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6505 : (List.range' 6505 10).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6515 : (List.range' 6515 10).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6525 : (List.range' 6525 10).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6535 : (List.range' 6535 10).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6545 : (List.range' 6545 10).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6555 : (List.range' 6555 10).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5043_6565 : (List.range' 6565 5).all (neighborCheck 5043)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5043 : (List.range' 5043 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5043 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5043_6467
        (checked_append 6472 5 5 partners5043_6472 partners5043_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5043_6482 partners5043_6487)
        (checked_append 6492 5 8 partners5043_6492 partners5043_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5043_6505
        (checked_append 6515 10 10 partners5043_6515 partners5043_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5043_6535 partners5043_6545)
        (checked_append 6555 10 5 partners5043_6555 partners5043_6565)))))

theorem coverRun5043 : (List.range' 5043 1).all checkCoverage=true :=
  cornerCoverage5043
set_option maxRecDepth 20000 in
theorem coverRun5044 : (List.range' 5044 2).all checkCoverage=true := indexed_coverage_range 5044 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5046_6467 : (List.range' 6467 5).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6472 : (List.range' 6472 5).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6477 : (List.range' 6477 5).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6482 : (List.range' 6482 5).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6487 : (List.range' 6487 5).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6492 : (List.range' 6492 5).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6497 : (List.range' 6497 8).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6505 : (List.range' 6505 10).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6515 : (List.range' 6515 10).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6525 : (List.range' 6525 10).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6535 : (List.range' 6535 10).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6545 : (List.range' 6545 10).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6555 : (List.range' 6555 10).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5046_6565 : (List.range' 6565 5).all (neighborCheck 5046)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5046 : (List.range' 5046 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5046 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5046_6467
        (checked_append 6472 5 5 partners5046_6472 partners5046_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5046_6482 partners5046_6487)
        (checked_append 6492 5 8 partners5046_6492 partners5046_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5046_6505
        (checked_append 6515 10 10 partners5046_6515 partners5046_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5046_6535 partners5046_6545)
        (checked_append 6555 10 5 partners5046_6555 partners5046_6565)))))

theorem coverRun5046 : (List.range' 5046 1).all checkCoverage=true :=
  cornerCoverage5046
set_option maxRecDepth 20000 in
theorem coverRun5047 : (List.range' 5047 2).all checkCoverage=true := indexed_coverage_range 5047 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5049_6467 : (List.range' 6467 5).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6472 : (List.range' 6472 5).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6477 : (List.range' 6477 5).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6482 : (List.range' 6482 5).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6487 : (List.range' 6487 5).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6492 : (List.range' 6492 5).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6497 : (List.range' 6497 8).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6505 : (List.range' 6505 10).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6515 : (List.range' 6515 10).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6525 : (List.range' 6525 10).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6535 : (List.range' 6535 10).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6545 : (List.range' 6545 10).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6555 : (List.range' 6555 10).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5049_6565 : (List.range' 6565 5).all (neighborCheck 5049)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5049 : (List.range' 5049 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5049 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5049_6467
        (checked_append 6472 5 5 partners5049_6472 partners5049_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5049_6482 partners5049_6487)
        (checked_append 6492 5 8 partners5049_6492 partners5049_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5049_6505
        (checked_append 6515 10 10 partners5049_6515 partners5049_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5049_6535 partners5049_6545)
        (checked_append 6555 10 5 partners5049_6555 partners5049_6565)))))

theorem coverRun5049 : (List.range' 5049 1).all checkCoverage=true :=
  cornerCoverage5049
set_option maxRecDepth 20000 in
theorem coverRun5050 : (List.range' 5050 2).all checkCoverage=true := indexed_coverage_range 5050 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5052_6467 : (List.range' 6467 5).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6472 : (List.range' 6472 5).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6477 : (List.range' 6477 5).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6482 : (List.range' 6482 5).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6487 : (List.range' 6487 5).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6492 : (List.range' 6492 5).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6497 : (List.range' 6497 8).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6505 : (List.range' 6505 10).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6515 : (List.range' 6515 10).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6525 : (List.range' 6525 10).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6535 : (List.range' 6535 10).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6545 : (List.range' 6545 10).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6555 : (List.range' 6555 10).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5052_6565 : (List.range' 6565 5).all (neighborCheck 5052)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5052 : (List.range' 5052 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5052 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5052_6467
        (checked_append 6472 5 5 partners5052_6472 partners5052_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5052_6482 partners5052_6487)
        (checked_append 6492 5 8 partners5052_6492 partners5052_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5052_6505
        (checked_append 6515 10 10 partners5052_6515 partners5052_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5052_6535 partners5052_6545)
        (checked_append 6555 10 5 partners5052_6555 partners5052_6565)))))

theorem coverRun5052 : (List.range' 5052 1).all checkCoverage=true :=
  cornerCoverage5052
set_option maxRecDepth 20000 in
theorem coverRun5053 : (List.range' 5053 2).all checkCoverage=true := indexed_coverage_range 5053 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar9_1 (a : Nat) (lo : 5040≤a) (hi : a<5055) : checkCoverage a=true := by
  by_cases s5047 : a<5047
  ·
    by_cases s5044 : a<5044
    ·
      by_cases s5043 : a<5043
      ·
        exact List.all_eq_true.mp coverRun5040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5043 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5046 : a<5046
      ·
        exact List.all_eq_true.mp coverRun5044 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5046 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5050 : a<5050
    ·
      by_cases s5049 : a<5049
      ·
        exact List.all_eq_true.mp coverRun5047 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5049 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5052 : a<5052
      ·
        exact List.all_eq_true.mp coverRun5050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5053 : a<5053
        ·
          exact List.all_eq_true.mp coverRun5052 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5053 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
