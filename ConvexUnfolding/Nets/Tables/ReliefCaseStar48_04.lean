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
private theorem partners26190_6570 : (List.range' 6570 5).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6575 : (List.range' 6575 5).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6580 : (List.range' 6580 5).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6585 : (List.range' 6585 5).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6590 : (List.range' 6590 5).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6595 : (List.range' 6595 7).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6602 : (List.range' 6602 10).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6612 : (List.range' 6612 10).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6622 : (List.range' 6622 10).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6632 : (List.range' 6632 10).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6642 : (List.range' 6642 10).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6652 : (List.range' 6652 10).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6662 : (List.range' 6662 10).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6672 : (List.range' 6672 10).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26190_6682 : (List.range' 6682 7).all (neighborCheck 26190)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26190 : (List.range' 26190 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26190 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26190_6570
        (checked_append 6575 5 5 partners26190_6575 partners26190_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26190_6585 partners26190_6590)
        (checked_append 6595 7 10 partners26190_6595 partners26190_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26190_6612 partners26190_6622)
        (checked_append 6632 10 10 partners26190_6632 partners26190_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26190_6652 partners26190_6662)
        (checked_append 6672 10 7 partners26190_6672 partners26190_6682)))))

theorem coverRun26190 : (List.range' 26190 1).all checkCoverage=true :=
  cornerCoverage26190
set_option maxRecDepth 20000 in
theorem coverRun26191 : (List.range' 26191 2).all checkCoverage=true := indexed_coverage_range 26191 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26193_6570 : (List.range' 6570 5).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6575 : (List.range' 6575 5).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6580 : (List.range' 6580 5).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6585 : (List.range' 6585 5).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6590 : (List.range' 6590 5).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6595 : (List.range' 6595 7).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6602 : (List.range' 6602 10).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6612 : (List.range' 6612 10).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6622 : (List.range' 6622 10).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6632 : (List.range' 6632 10).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6642 : (List.range' 6642 10).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6652 : (List.range' 6652 10).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6662 : (List.range' 6662 10).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6672 : (List.range' 6672 10).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26193_6682 : (List.range' 6682 7).all (neighborCheck 26193)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26193 : (List.range' 26193 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26193 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26193_6570
        (checked_append 6575 5 5 partners26193_6575 partners26193_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26193_6585 partners26193_6590)
        (checked_append 6595 7 10 partners26193_6595 partners26193_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26193_6612 partners26193_6622)
        (checked_append 6632 10 10 partners26193_6632 partners26193_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26193_6652 partners26193_6662)
        (checked_append 6672 10 7 partners26193_6672 partners26193_6682)))))

theorem coverRun26193 : (List.range' 26193 1).all checkCoverage=true :=
  cornerCoverage26193
set_option maxRecDepth 20000 in
theorem coverRun26194 : (List.range' 26194 16).all checkCoverage=true := indexed_coverage_range 26194 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26210 : (List.range' 26210 16).all checkCoverage=true := indexed_coverage_range 26210 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26226 : (List.range' 26226 16).all checkCoverage=true := indexed_coverage_range 26226 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26242 : (List.range' 26242 16).all checkCoverage=true := indexed_coverage_range 26242 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26258 : (List.range' 26258 16).all checkCoverage=true := indexed_coverage_range 26258 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26274 : (List.range' 26274 16).all checkCoverage=true := indexed_coverage_range 26274 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26290 : (List.range' 26290 16).all checkCoverage=true := indexed_coverage_range 26290 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26306 : (List.range' 26306 16).all checkCoverage=true := indexed_coverage_range 26306 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26322 : (List.range' 26322 16).all checkCoverage=true := indexed_coverage_range 26322 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26338 : (List.range' 26338 16).all checkCoverage=true := indexed_coverage_range 26338 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26354 : (List.range' 26354 16).all checkCoverage=true := indexed_coverage_range 26354 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar48_4 (a : Nat) (lo : 26190≤a) (hi : a<26370) : checkCoverage a=true := by
  by_cases s26258 : a<26258
  ·
    by_cases s26194 : a<26194
    ·
      by_cases s26191 : a<26191
      ·
        exact List.all_eq_true.mp coverRun26190 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26193 : a<26193
        ·
          exact List.all_eq_true.mp coverRun26191 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26193 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26226 : a<26226
      ·
        by_cases s26210 : a<26210
        ·
          exact List.all_eq_true.mp coverRun26194 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26210 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26242 : a<26242
        ·
          exact List.all_eq_true.mp coverRun26226 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26242 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26306 : a<26306
    ·
      by_cases s26274 : a<26274
      ·
        exact List.all_eq_true.mp coverRun26258 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26290 : a<26290
        ·
          exact List.all_eq_true.mp coverRun26274 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26290 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26338 : a<26338
      ·
        by_cases s26322 : a<26322
        ·
          exact List.all_eq_true.mp coverRun26306 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26322 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26354 : a<26354
        ·
          exact List.all_eq_true.mp coverRun26338 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26354 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
