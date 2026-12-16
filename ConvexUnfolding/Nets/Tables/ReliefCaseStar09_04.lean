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
private theorem partners5079_6467 : (List.range' 6467 5).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6472 : (List.range' 6472 5).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6477 : (List.range' 6477 5).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6482 : (List.range' 6482 5).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6487 : (List.range' 6487 5).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6492 : (List.range' 6492 5).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6497 : (List.range' 6497 8).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6505 : (List.range' 6505 10).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6515 : (List.range' 6515 10).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6525 : (List.range' 6525 10).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6535 : (List.range' 6535 10).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6545 : (List.range' 6545 10).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6555 : (List.range' 6555 10).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5079_6565 : (List.range' 6565 5).all (neighborCheck 5079)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5079 : (List.range' 5079 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5079 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5079_6467
        (checked_append 6472 5 5 partners5079_6472 partners5079_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5079_6482 partners5079_6487)
        (checked_append 6492 5 8 partners5079_6492 partners5079_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5079_6505
        (checked_append 6515 10 10 partners5079_6515 partners5079_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5079_6535 partners5079_6545)
        (checked_append 6555 10 5 partners5079_6555 partners5079_6565)))))

theorem coverRun5079 : (List.range' 5079 1).all checkCoverage=true :=
  cornerCoverage5079
set_option maxRecDepth 20000 in
theorem coverRun5080 : (List.range' 5080 2).all checkCoverage=true := indexed_coverage_range 5080 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5082_6467 : (List.range' 6467 5).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6472 : (List.range' 6472 5).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6477 : (List.range' 6477 5).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6482 : (List.range' 6482 5).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6487 : (List.range' 6487 5).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6492 : (List.range' 6492 5).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6497 : (List.range' 6497 8).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6505 : (List.range' 6505 10).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6515 : (List.range' 6515 10).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6525 : (List.range' 6525 10).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6535 : (List.range' 6535 10).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6545 : (List.range' 6545 10).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6555 : (List.range' 6555 10).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5082_6565 : (List.range' 6565 5).all (neighborCheck 5082)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5082 : (List.range' 5082 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5082 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5082_6467
        (checked_append 6472 5 5 partners5082_6472 partners5082_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5082_6482 partners5082_6487)
        (checked_append 6492 5 8 partners5082_6492 partners5082_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5082_6505
        (checked_append 6515 10 10 partners5082_6515 partners5082_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5082_6535 partners5082_6545)
        (checked_append 6555 10 5 partners5082_6555 partners5082_6565)))))

theorem coverRun5082 : (List.range' 5082 1).all checkCoverage=true :=
  cornerCoverage5082
set_option maxRecDepth 20000 in
theorem coverRun5083 : (List.range' 5083 2).all checkCoverage=true := indexed_coverage_range 5083 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners5085_6467 : (List.range' 6467 5).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6472 : (List.range' 6472 5).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6477 : (List.range' 6477 5).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6482 : (List.range' 6482 5).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6487 : (List.range' 6487 5).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6492 : (List.range' 6492 5).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6497 : (List.range' 6497 8).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6505 : (List.range' 6505 10).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6515 : (List.range' 6515 10).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6525 : (List.range' 6525 10).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6535 : (List.range' 6535 10).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6545 : (List.range' 6545 10).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6555 : (List.range' 6555 10).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners5085_6565 : (List.range' 6565 5).all (neighborCheck 5085)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage5085 : (List.range' 5085 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 5085 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners5085_6467
        (checked_append 6472 5 5 partners5085_6472 partners5085_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners5085_6482 partners5085_6487)
        (checked_append 6492 5 8 partners5085_6492 partners5085_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners5085_6505
        (checked_append 6515 10 10 partners5085_6515 partners5085_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners5085_6535 partners5085_6545)
        (checked_append 6555 10 5 partners5085_6555 partners5085_6565)))))

theorem coverRun5085 : (List.range' 5085 1).all checkCoverage=true :=
  cornerCoverage5085
set_option maxRecDepth 20000 in
theorem coverRun5086 : (List.range' 5086 16).all checkCoverage=true := indexed_coverage_range 5086 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5102 : (List.range' 5102 16).all checkCoverage=true := indexed_coverage_range 5102 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5118 : (List.range' 5118 16).all checkCoverage=true := indexed_coverage_range 5118 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5134 : (List.range' 5134 16).all checkCoverage=true := indexed_coverage_range 5134 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5150 : (List.range' 5150 16).all checkCoverage=true := indexed_coverage_range 5150 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5166 : (List.range' 5166 16).all checkCoverage=true := indexed_coverage_range 5166 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5182 : (List.range' 5182 16).all checkCoverage=true := indexed_coverage_range 5182 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5198 : (List.range' 5198 16).all checkCoverage=true := indexed_coverage_range 5198 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5214 : (List.range' 5214 16).all checkCoverage=true := indexed_coverage_range 5214 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5230 : (List.range' 5230 16).all checkCoverage=true := indexed_coverage_range 5230 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun5246 : (List.range' 5246 13).all checkCoverage=true := indexed_coverage_range 5246 13 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar9_4 (a : Nat) (lo : 5079≤a) (hi : a<5259) : checkCoverage a=true := by
  by_cases s5134 : a<5134
  ·
    by_cases s5085 : a<5085
    ·
      by_cases s5082 : a<5082
      ·
        by_cases s5080 : a<5080
        ·
          exact List.all_eq_true.mp coverRun5079 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5083 : a<5083
        ·
          exact List.all_eq_true.mp coverRun5082 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5083 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5102 : a<5102
      ·
        by_cases s5086 : a<5086
        ·
          exact List.all_eq_true.mp coverRun5085 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5118 : a<5118
        ·
          exact List.all_eq_true.mp coverRun5102 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5118 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5198 : a<5198
    ·
      by_cases s5166 : a<5166
      ·
        by_cases s5150 : a<5150
        ·
          exact List.all_eq_true.mp coverRun5134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5182 : a<5182
        ·
          exact List.all_eq_true.mp coverRun5166 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5230 : a<5230
      ·
        by_cases s5214 : a<5214
        ·
          exact List.all_eq_true.mp coverRun5198 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5214 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5246 : a<5246
        ·
          exact List.all_eq_true.mp coverRun5230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun5246 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
