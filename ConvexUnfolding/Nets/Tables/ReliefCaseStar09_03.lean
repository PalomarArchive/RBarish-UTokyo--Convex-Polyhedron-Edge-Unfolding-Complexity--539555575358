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
private theorem partners5067_6467 : (List.range' 6467 5).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6472 : (List.range' 6472 5).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6477 : (List.range' 6477 5).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6482 : (List.range' 6482 5).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6487 : (List.range' 6487 5).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6492 : (List.range' 6492 5).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6497 : (List.range' 6497 8).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6505 : (List.range' 6505 10).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6515 : (List.range' 6515 10).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6525 : (List.range' 6525 10).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6535 : (List.range' 6535 10).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6545 : (List.range' 6545 10).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6555 : (List.range' 6555 10).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5067_6565 : (List.range' 6565 5).all (neighborCheck 5067)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5067 : (List.range' 5067 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5067 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5067_6467
        (checked_append 6472 5 5 partners5067_6472 partners5067_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5067_6482 partners5067_6487)
        (checked_append 6492 5 8 partners5067_6492 partners5067_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5067_6505
        (checked_append 6515 10 10 partners5067_6515 partners5067_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5067_6535 partners5067_6545)
        (checked_append 6555 10 5 partners5067_6555 partners5067_6565)))))

theorem coverRun5067 : (List.range' 5067 1).all checkCoverage=true :=
  cornerCoverage5067
set_option maxRecDepth 20000 in
theorem coverRun5068 : (List.range' 5068 2).all checkCoverage=true := indexed_coverage_range 5068 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5070_6467 : (List.range' 6467 5).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6472 : (List.range' 6472 5).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6477 : (List.range' 6477 5).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6482 : (List.range' 6482 5).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6487 : (List.range' 6487 5).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6492 : (List.range' 6492 5).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6497 : (List.range' 6497 8).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6505 : (List.range' 6505 10).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6515 : (List.range' 6515 10).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6525 : (List.range' 6525 10).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6535 : (List.range' 6535 10).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6545 : (List.range' 6545 10).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6555 : (List.range' 6555 10).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5070_6565 : (List.range' 6565 5).all (neighborCheck 5070)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5070 : (List.range' 5070 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5070 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5070_6467
        (checked_append 6472 5 5 partners5070_6472 partners5070_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5070_6482 partners5070_6487)
        (checked_append 6492 5 8 partners5070_6492 partners5070_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5070_6505
        (checked_append 6515 10 10 partners5070_6515 partners5070_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5070_6535 partners5070_6545)
        (checked_append 6555 10 5 partners5070_6555 partners5070_6565)))))

theorem coverRun5070 : (List.range' 5070 1).all checkCoverage=true :=
  cornerCoverage5070
set_option maxRecDepth 20000 in
theorem coverRun5071 : (List.range' 5071 2).all checkCoverage=true := indexed_coverage_range 5071 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5073_6467 : (List.range' 6467 5).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6472 : (List.range' 6472 5).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6477 : (List.range' 6477 5).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6482 : (List.range' 6482 5).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6487 : (List.range' 6487 5).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6492 : (List.range' 6492 5).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6497 : (List.range' 6497 8).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6505 : (List.range' 6505 10).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6515 : (List.range' 6515 10).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6525 : (List.range' 6525 10).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6535 : (List.range' 6535 10).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6545 : (List.range' 6545 10).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6555 : (List.range' 6555 10).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5073_6565 : (List.range' 6565 5).all (neighborCheck 5073)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5073 : (List.range' 5073 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5073 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5073_6467
        (checked_append 6472 5 5 partners5073_6472 partners5073_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5073_6482 partners5073_6487)
        (checked_append 6492 5 8 partners5073_6492 partners5073_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5073_6505
        (checked_append 6515 10 10 partners5073_6515 partners5073_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5073_6535 partners5073_6545)
        (checked_append 6555 10 5 partners5073_6555 partners5073_6565)))))

theorem coverRun5073 : (List.range' 5073 1).all checkCoverage=true :=
  cornerCoverage5073
set_option maxRecDepth 20000 in
theorem coverRun5074 : (List.range' 5074 2).all checkCoverage=true := indexed_coverage_range 5074 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5076_6467 : (List.range' 6467 5).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6472 : (List.range' 6472 5).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6477 : (List.range' 6477 5).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6482 : (List.range' 6482 5).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6487 : (List.range' 6487 5).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6492 : (List.range' 6492 5).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6497 : (List.range' 6497 8).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6505 : (List.range' 6505 10).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6515 : (List.range' 6515 10).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6525 : (List.range' 6525 10).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6535 : (List.range' 6535 10).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6545 : (List.range' 6545 10).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6555 : (List.range' 6555 10).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5076_6565 : (List.range' 6565 5).all (neighborCheck 5076)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5076 : (List.range' 5076 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5076 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5076_6467
        (checked_append 6472 5 5 partners5076_6472 partners5076_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5076_6482 partners5076_6487)
        (checked_append 6492 5 8 partners5076_6492 partners5076_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5076_6505
        (checked_append 6515 10 10 partners5076_6515 partners5076_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5076_6535 partners5076_6545)
        (checked_append 6555 10 5 partners5076_6555 partners5076_6565)))))

theorem coverRun5076 : (List.range' 5076 1).all checkCoverage=true :=
  cornerCoverage5076
set_option maxRecDepth 20000 in
theorem coverRun5077 : (List.range' 5077 2).all checkCoverage=true := indexed_coverage_range 5077 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar9_3 (a : Nat) (lo : 5067≤a) (hi : a<5079) : checkCoverage a=true := by
  by_cases s5073 : a<5073
  ·
    by_cases s5070 : a<5070
    ·
      by_cases s5068 : a<5068
      ·
        exact List.all_eq_true.mp coverRun5067 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5068 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5071 : a<5071
      ·
        exact List.all_eq_true.mp coverRun5070 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5071 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5076 : a<5076
    ·
      by_cases s5074 : a<5074
      ·
        exact List.all_eq_true.mp coverRun5073 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5074 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5077 : a<5077
      ·
        exact List.all_eq_true.mp coverRun5076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun5077 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
