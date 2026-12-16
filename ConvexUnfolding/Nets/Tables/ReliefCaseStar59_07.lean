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
private theorem partners32034_6467 : (List.range' 6467 5).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6472 : (List.range' 6472 5).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6477 : (List.range' 6477 5).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6482 : (List.range' 6482 5).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6487 : (List.range' 6487 5).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6492 : (List.range' 6492 5).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6497 : (List.range' 6497 7).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6504 : (List.range' 6504 10).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6514 : (List.range' 6514 10).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6524 : (List.range' 6524 10).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6534 : (List.range' 6534 10).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6544 : (List.range' 6544 10).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6554 : (List.range' 6554 10).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32034_6564 : (List.range' 6564 6).all (neighborCheck 32034)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32034 : (List.range' 32034 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32034 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32034_6467
        (checked_append 6472 5 5 partners32034_6472 partners32034_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32034_6482 partners32034_6487)
        (checked_append 6492 5 7 partners32034_6492 partners32034_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32034_6504
        (checked_append 6514 10 10 partners32034_6514 partners32034_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32034_6534 partners32034_6544)
        (checked_append 6554 10 6 partners32034_6554 partners32034_6564)))))

theorem coverRun32034 : (List.range' 32034 1).all checkCoverage=true :=
  cornerCoverage32034
set_option maxRecDepth 20000 in
theorem coverRun32035 : (List.range' 32035 2).all checkCoverage=true := indexed_coverage_range 32035 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32037_6467 : (List.range' 6467 5).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6472 : (List.range' 6472 5).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6477 : (List.range' 6477 5).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6482 : (List.range' 6482 5).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6487 : (List.range' 6487 5).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6492 : (List.range' 6492 5).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6497 : (List.range' 6497 7).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6504 : (List.range' 6504 10).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6514 : (List.range' 6514 10).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6524 : (List.range' 6524 10).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6534 : (List.range' 6534 10).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6544 : (List.range' 6544 10).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6554 : (List.range' 6554 10).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32037_6564 : (List.range' 6564 6).all (neighborCheck 32037)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32037 : (List.range' 32037 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32037 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32037_6467
        (checked_append 6472 5 5 partners32037_6472 partners32037_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32037_6482 partners32037_6487)
        (checked_append 6492 5 7 partners32037_6492 partners32037_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32037_6504
        (checked_append 6514 10 10 partners32037_6514 partners32037_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32037_6534 partners32037_6544)
        (checked_append 6554 10 6 partners32037_6554 partners32037_6564)))))

theorem coverRun32037 : (List.range' 32037 1).all checkCoverage=true :=
  cornerCoverage32037
set_option maxRecDepth 20000 in
theorem coverRun32038 : (List.range' 32038 2).all checkCoverage=true := indexed_coverage_range 32038 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners32040_6467 : (List.range' 6467 5).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6472 : (List.range' 6472 5).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6477 : (List.range' 6477 5).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6482 : (List.range' 6482 5).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6487 : (List.range' 6487 5).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6492 : (List.range' 6492 5).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6497 : (List.range' 6497 7).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6504 : (List.range' 6504 10).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6514 : (List.range' 6514 10).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6524 : (List.range' 6524 10).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6534 : (List.range' 6534 10).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6544 : (List.range' 6544 10).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6554 : (List.range' 6554 10).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners32040_6564 : (List.range' 6564 6).all (neighborCheck 32040)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage32040 : (List.range' 32040 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 32040 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 37 66
    (checked_append 6467 15 22
      (checked_append 6467 5 10
        partners32040_6467
        (checked_append 6472 5 5 partners32040_6472 partners32040_6477))
      (checked_append 6482 10 12
        (checked_append 6482 5 5 partners32040_6482 partners32040_6487)
        (checked_append 6492 5 7 partners32040_6492 partners32040_6497)))
    (checked_append 6504 30 36
      (checked_append 6504 10 20
        partners32040_6504
        (checked_append 6514 10 10 partners32040_6514 partners32040_6524))
      (checked_append 6534 20 16
        (checked_append 6534 10 10 partners32040_6534 partners32040_6544)
        (checked_append 6554 10 6 partners32040_6554 partners32040_6564)))))

theorem coverRun32040 : (List.range' 32040 1).all checkCoverage=true :=
  cornerCoverage32040
set_option maxRecDepth 20000 in
theorem coverRun32041 : (List.range' 32041 16).all checkCoverage=true := indexed_coverage_range 32041 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32057 : (List.range' 32057 16).all checkCoverage=true := indexed_coverage_range 32057 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32073 : (List.range' 32073 16).all checkCoverage=true := indexed_coverage_range 32073 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32089 : (List.range' 32089 16).all checkCoverage=true := indexed_coverage_range 32089 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32105 : (List.range' 32105 16).all checkCoverage=true := indexed_coverage_range 32105 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32121 : (List.range' 32121 16).all checkCoverage=true := indexed_coverage_range 32121 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32137 : (List.range' 32137 16).all checkCoverage=true := indexed_coverage_range 32137 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32153 : (List.range' 32153 16).all checkCoverage=true := indexed_coverage_range 32153 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32169 : (List.range' 32169 16).all checkCoverage=true := indexed_coverage_range 32169 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32185 : (List.range' 32185 16).all checkCoverage=true := indexed_coverage_range 32185 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun32201 : (List.range' 32201 13).all checkCoverage=true := indexed_coverage_range 32201 13 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar59_7 (a : Nat) (lo : 32034≤a) (hi : a<32214) : checkCoverage a=true := by
  by_cases s32089 : a<32089
  ·
    by_cases s32040 : a<32040
    ·
      by_cases s32037 : a<32037
      ·
        by_cases s32035 : a<32035
        ·
          exact List.all_eq_true.mp coverRun32034 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32035 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32038 : a<32038
        ·
          exact List.all_eq_true.mp coverRun32037 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32057 : a<32057
      ·
        by_cases s32041 : a<32041
        ·
          exact List.all_eq_true.mp coverRun32040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32041 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32073 : a<32073
        ·
          exact List.all_eq_true.mp coverRun32057 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32073 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32153 : a<32153
    ·
      by_cases s32121 : a<32121
      ·
        by_cases s32105 : a<32105
        ·
          exact List.all_eq_true.mp coverRun32089 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32105 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32137 : a<32137
        ·
          exact List.all_eq_true.mp coverRun32121 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32137 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32185 : a<32185
      ·
        by_cases s32169 : a<32169
        ·
          exact List.all_eq_true.mp coverRun32153 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32169 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32201 : a<32201
        ·
          exact List.all_eq_true.mp coverRun32185 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32201 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
