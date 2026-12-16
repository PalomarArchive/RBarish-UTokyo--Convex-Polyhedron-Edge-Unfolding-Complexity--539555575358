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
theorem coverRun26100 : (List.range' 26100 16).all checkCoverage=true := indexed_coverage_range 26100 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26116 : (List.range' 26116 16).all checkCoverage=true := indexed_coverage_range 26116 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26132 : (List.range' 26132 2).all checkCoverage=true := indexed_coverage_range 26132 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26134_6570 : (List.range' 6570 5).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6575 : (List.range' 6575 5).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6580 : (List.range' 6580 5).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6585 : (List.range' 6585 5).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6590 : (List.range' 6590 5).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6595 : (List.range' 6595 7).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6602 : (List.range' 6602 10).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6612 : (List.range' 6612 10).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6622 : (List.range' 6622 10).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6632 : (List.range' 6632 10).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6642 : (List.range' 6642 10).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6652 : (List.range' 6652 10).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6662 : (List.range' 6662 10).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6672 : (List.range' 6672 10).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26134_6682 : (List.range' 6682 7).all (neighborCheck 26134)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26134 : (List.range' 26134 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26134 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26134_6570
        (checked_append 6575 5 5 partners26134_6575 partners26134_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26134_6585 partners26134_6590)
        (checked_append 6595 7 10 partners26134_6595 partners26134_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26134_6612 partners26134_6622)
        (checked_append 6632 10 10 partners26134_6632 partners26134_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26134_6652 partners26134_6662)
        (checked_append 6672 10 7 partners26134_6672 partners26134_6682)))))

theorem coverRun26134 : (List.range' 26134 1).all checkCoverage=true :=
  cornerCoverage26134
set_option maxRecDepth 20000 in
theorem coverRun26135 : (List.range' 26135 16).all checkCoverage=true := indexed_coverage_range 26135 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun26151 : (List.range' 26151 6).all checkCoverage=true := indexed_coverage_range 26151 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26157_6570 : (List.range' 6570 5).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6575 : (List.range' 6575 5).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6580 : (List.range' 6580 5).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6585 : (List.range' 6585 5).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6590 : (List.range' 6590 5).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6595 : (List.range' 6595 7).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6602 : (List.range' 6602 10).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6612 : (List.range' 6612 10).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6622 : (List.range' 6622 10).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6632 : (List.range' 6632 10).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6642 : (List.range' 6642 10).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6652 : (List.range' 6652 10).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6662 : (List.range' 6662 10).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6672 : (List.range' 6672 10).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26157_6682 : (List.range' 6682 7).all (neighborCheck 26157)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26157 : (List.range' 26157 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26157 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26157_6570
        (checked_append 6575 5 5 partners26157_6575 partners26157_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26157_6585 partners26157_6590)
        (checked_append 6595 7 10 partners26157_6595 partners26157_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26157_6612 partners26157_6622)
        (checked_append 6632 10 10 partners26157_6632 partners26157_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26157_6652 partners26157_6662)
        (checked_append 6672 10 7 partners26157_6672 partners26157_6682)))))

theorem coverRun26157 : (List.range' 26157 1).all checkCoverage=true :=
  cornerCoverage26157
set_option maxRecDepth 20000 in
theorem coverRun26158 : (List.range' 26158 2).all checkCoverage=true := indexed_coverage_range 26158 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26160_6570 : (List.range' 6570 5).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6575 : (List.range' 6575 5).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6580 : (List.range' 6580 5).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6585 : (List.range' 6585 5).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6590 : (List.range' 6590 5).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6595 : (List.range' 6595 7).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6602 : (List.range' 6602 10).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6612 : (List.range' 6612 10).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6622 : (List.range' 6622 10).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6632 : (List.range' 6632 10).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6642 : (List.range' 6642 10).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6652 : (List.range' 6652 10).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6662 : (List.range' 6662 10).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6672 : (List.range' 6672 10).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26160_6682 : (List.range' 6682 7).all (neighborCheck 26160)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26160 : (List.range' 26160 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26160 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26160_6570
        (checked_append 6575 5 5 partners26160_6575 partners26160_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26160_6585 partners26160_6590)
        (checked_append 6595 7 10 partners26160_6595 partners26160_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26160_6612 partners26160_6622)
        (checked_append 6632 10 10 partners26160_6632 partners26160_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26160_6652 partners26160_6662)
        (checked_append 6672 10 7 partners26160_6672 partners26160_6682)))))

theorem coverRun26160 : (List.range' 26160 1).all checkCoverage=true :=
  cornerCoverage26160
set_option maxRecDepth 20000 in
theorem coverRun26161 : (List.range' 26161 2).all checkCoverage=true := indexed_coverage_range 26161 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners26163_6570 : (List.range' 6570 5).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6575 : (List.range' 6575 5).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6580 : (List.range' 6580 5).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6585 : (List.range' 6585 5).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6590 : (List.range' 6590 5).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6595 : (List.range' 6595 7).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6602 : (List.range' 6602 10).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6612 : (List.range' 6612 10).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6622 : (List.range' 6622 10).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6632 : (List.range' 6632 10).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6642 : (List.range' 6642 10).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6652 : (List.range' 6652 10).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6662 : (List.range' 6662 10).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6672 : (List.range' 6672 10).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners26163_6682 : (List.range' 6682 7).all (neighborCheck 26163)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage26163 : (List.range' 26163 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 26163 6570 119 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6570 42 77
    (checked_append 6570 15 27
      (checked_append 6570 5 10
        partners26163_6570
        (checked_append 6575 5 5 partners26163_6575 partners26163_6580))
      (checked_append 6585 10 17
        (checked_append 6585 5 5 partners26163_6585 partners26163_6590)
        (checked_append 6595 7 10 partners26163_6595 partners26163_6602)))
    (checked_append 6612 40 37
      (checked_append 6612 20 20
        (checked_append 6612 10 10 partners26163_6612 partners26163_6622)
        (checked_append 6632 10 10 partners26163_6632 partners26163_6642))
      (checked_append 6652 20 17
        (checked_append 6652 10 10 partners26163_6652 partners26163_6662)
        (checked_append 6672 10 7 partners26163_6672 partners26163_6682)))))

theorem coverRun26163 : (List.range' 26163 1).all checkCoverage=true :=
  cornerCoverage26163
set_option maxRecDepth 20000 in
theorem coverRun26164 : (List.range' 26164 2).all checkCoverage=true := indexed_coverage_range 26164 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar48_1 (a : Nat) (lo : 26100≤a) (hi : a<26166) : checkCoverage a=true := by
  by_cases s26157 : a<26157
  ·
    by_cases s26134 : a<26134
    ·
      by_cases s26116 : a<26116
      ·
        exact List.all_eq_true.mp coverRun26100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26132 : a<26132
        ·
          exact List.all_eq_true.mp coverRun26116 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26132 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26135 : a<26135
      ·
        exact List.all_eq_true.mp coverRun26134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26151 : a<26151
        ·
          exact List.all_eq_true.mp coverRun26135 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26151 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26161 : a<26161
    ·
      by_cases s26158 : a<26158
      ·
        exact List.all_eq_true.mp coverRun26157 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26160 : a<26160
        ·
          exact List.all_eq_true.mp coverRun26158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26163 : a<26163
      ·
        exact List.all_eq_true.mp coverRun26161 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26164 : a<26164
        ·
          exact List.all_eq_true.mp coverRun26163 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun26164 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
