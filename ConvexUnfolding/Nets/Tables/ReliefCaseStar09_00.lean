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
theorem coverRun4860 : (List.range' 4860 16).all checkCoverage=true := indexed_coverage_range 4860 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun4876 : (List.range' 4876 16).all checkCoverage=true := indexed_coverage_range 4876 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun4892 : (List.range' 4892 16).all checkCoverage=true := indexed_coverage_range 4892 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun4908 : (List.range' 4908 16).all checkCoverage=true := indexed_coverage_range 4908 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun4924 : (List.range' 4924 16).all checkCoverage=true := indexed_coverage_range 4924 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun4940 : (List.range' 4940 16).all checkCoverage=true := indexed_coverage_range 4940 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun4956 : (List.range' 4956 16).all checkCoverage=true := indexed_coverage_range 4956 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun4972 : (List.range' 4972 12).all checkCoverage=true := indexed_coverage_range 4972 12 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners4984_6467 : (List.range' 6467 5).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6472 : (List.range' 6472 5).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6477 : (List.range' 6477 5).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6482 : (List.range' 6482 5).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6487 : (List.range' 6487 5).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6492 : (List.range' 6492 5).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6497 : (List.range' 6497 8).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6505 : (List.range' 6505 10).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6515 : (List.range' 6515 10).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6525 : (List.range' 6525 10).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6535 : (List.range' 6535 10).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6545 : (List.range' 6545 10).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6555 : (List.range' 6555 10).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners4984_6565 : (List.range' 6565 5).all (neighborCheck 4984)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage4984 : (List.range' 4984 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 4984 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners4984_6467
        (checked_append 6472 5 5 partners4984_6472 partners4984_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners4984_6482 partners4984_6487)
        (checked_append 6492 5 8 partners4984_6492 partners4984_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners4984_6505
        (checked_append 6515 10 10 partners4984_6515 partners4984_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners4984_6535 partners4984_6545)
        (checked_append 6555 10 5 partners4984_6555 partners4984_6565)))))

theorem coverRun4984 : (List.range' 4984 1).all checkCoverage=true :=
  cornerCoverage4984
set_option maxRecDepth 20000 in
theorem coverRun4985 : (List.range' 4985 16).all checkCoverage=true := indexed_coverage_range 4985 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5001 : (List.range' 5001 5).all checkCoverage=true := indexed_coverage_range 5001 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5006_6467 : (List.range' 6467 5).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6472 : (List.range' 6472 5).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6477 : (List.range' 6477 5).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6482 : (List.range' 6482 5).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6487 : (List.range' 6487 5).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6492 : (List.range' 6492 5).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6497 : (List.range' 6497 8).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6505 : (List.range' 6505 10).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6515 : (List.range' 6515 10).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6525 : (List.range' 6525 10).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6535 : (List.range' 6535 10).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6545 : (List.range' 6545 10).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6555 : (List.range' 6555 10).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5006_6565 : (List.range' 6565 5).all (neighborCheck 5006)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5006 : (List.range' 5006 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5006 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5006_6467
        (checked_append 6472 5 5 partners5006_6472 partners5006_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5006_6482 partners5006_6487)
        (checked_append 6492 5 8 partners5006_6492 partners5006_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5006_6505
        (checked_append 6515 10 10 partners5006_6515 partners5006_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5006_6535 partners5006_6545)
        (checked_append 6555 10 5 partners5006_6555 partners5006_6565)))))

theorem coverRun5006 : (List.range' 5006 1).all checkCoverage=true :=
  cornerCoverage5006
set_option maxRecDepth 20000 in
theorem coverRun5007 : (List.range' 5007 16).all checkCoverage=true := indexed_coverage_range 5007 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5023 : (List.range' 5023 16).all checkCoverage=true := indexed_coverage_range 5023 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5039 : (List.range' 5039 1).all checkCoverage=true := indexed_coverage_range 5039 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar9_0 (a : Nat) (lo : 4860≤a) (hi : a<5040) : checkCoverage a=true := by
  by_cases s4972 : a<4972
  ·
    by_cases s4908 : a<4908
    ·
      by_cases s4876 : a<4876
      ·
        exact List.all_eq_true.mp coverRun4860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4892 : a<4892
        ·
          exact List.all_eq_true.mp coverRun4876 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun4892 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4940 : a<4940
      ·
        by_cases s4924 : a<4924
        ·
          exact List.all_eq_true.mp coverRun4908 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun4924 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4956 : a<4956
        ·
          exact List.all_eq_true.mp coverRun4940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun4956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5006 : a<5006
    ·
      by_cases s4985 : a<4985
      ·
        by_cases s4984 : a<4984
        ·
          exact List.all_eq_true.mp coverRun4972 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun4984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5001 : a<5001
        ·
          exact List.all_eq_true.mp coverRun4985 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5001 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5023 : a<5023
      ·
        by_cases s5007 : a<5007
        ·
          exact List.all_eq_true.mp coverRun5006 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5007 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5039 : a<5039
        ·
          exact List.all_eq_true.mp coverRun5023 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5039 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
