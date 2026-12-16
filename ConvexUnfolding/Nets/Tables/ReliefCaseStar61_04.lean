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
private theorem partners33102_13808 : (List.range' 13808 5).all (neighborCheck 33102)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33102_13813 : (List.range' 13813 6).all (neighborCheck 33102)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33102_13819 : (List.range' 13819 5).all (neighborCheck 33102)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33102_13824 : (List.range' 13824 2).all (neighborCheck 33102)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33102 : (List.range' 33102 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33102 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 5 6 partners33102_13808 partners33102_13813)
    (checked_append 13819 5 2 partners33102_13819 partners33102_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33103 : (List.range' 33103 2).all checkCoverage=true := indexed_coverage_range 33103 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33102 : (List.range' 33102 3).all checkCoverage=true :=
  (checked_append 33102 1 2 cornerCoverage33102 cornerBlock33103)
set_option maxRecDepth 20000 in
private theorem partners33105_13808 : (List.range' 13808 5).all (neighborCheck 33105)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33105_13813 : (List.range' 13813 6).all (neighborCheck 33105)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33105_13819 : (List.range' 13819 5).all (neighborCheck 33105)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33105_13824 : (List.range' 13824 2).all (neighborCheck 33105)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33105 : (List.range' 33105 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33105 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 5 6 partners33105_13808 partners33105_13813)
    (checked_append 13819 5 2 partners33105_13819 partners33105_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33106 : (List.range' 33106 2).all checkCoverage=true := indexed_coverage_range 33106 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33105 : (List.range' 33105 3).all checkCoverage=true :=
  (checked_append 33105 1 2 cornerCoverage33105 cornerBlock33106)
set_option maxRecDepth 20000 in
private theorem partners33108_13808 : (List.range' 13808 5).all (neighborCheck 33108)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33108_13813 : (List.range' 13813 5).all (neighborCheck 33108)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33108_13818 : (List.range' 13818 6).all (neighborCheck 33108)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33108_13824 : (List.range' 13824 2).all (neighborCheck 33108)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33108 : (List.range' 33108 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33108 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 10 8
    (checked_append 13808 5 5 partners33108_13808 partners33108_13813)
    (checked_append 13818 6 2 partners33108_13818 partners33108_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33109 : (List.range' 33109 2).all checkCoverage=true := indexed_coverage_range 33109 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33108 : (List.range' 33108 3).all checkCoverage=true :=
  (checked_append 33108 1 2 cornerCoverage33108 cornerBlock33109)
set_option maxRecDepth 20000 in
private theorem partners33111_13808 : (List.range' 13808 5).all (neighborCheck 33111)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33111_13813 : (List.range' 13813 5).all (neighborCheck 33111)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33111_13818 : (List.range' 13818 6).all (neighborCheck 33111)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33111_13824 : (List.range' 13824 2).all (neighborCheck 33111)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33111 : (List.range' 33111 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33111 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 10 8
    (checked_append 13808 5 5 partners33111_13808 partners33111_13813)
    (checked_append 13818 6 2 partners33111_13818 partners33111_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33112 : (List.range' 33112 2).all checkCoverage=true := indexed_coverage_range 33112 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33111 : (List.range' 33111 3).all checkCoverage=true :=
  (checked_append 33111 1 2 cornerCoverage33111 cornerBlock33112)
set_option maxRecDepth 20000 in
private theorem partners33114_13808 : (List.range' 13808 5).all (neighborCheck 33114)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33114_13813 : (List.range' 13813 5).all (neighborCheck 33114)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33114_13818 : (List.range' 13818 6).all (neighborCheck 33114)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33114_13824 : (List.range' 13824 2).all (neighborCheck 33114)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33114 : (List.range' 33114 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33114 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 10 8
    (checked_append 13808 5 5 partners33114_13808 partners33114_13813)
    (checked_append 13818 6 2 partners33114_13818 partners33114_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33115 : (List.range' 33115 1).all checkCoverage=true := indexed_coverage_range 33115 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33114 : (List.range' 33114 2).all checkCoverage=true :=
  (checked_append 33114 1 1 cornerCoverage33114 cornerBlock33115)
set_option maxRecDepth 20000 in
private theorem cornerBlock33116 : (List.range' 33116 1).all checkCoverage=true := indexed_coverage_range 33116 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33117_13808 : (List.range' 13808 5).all (neighborCheck 33117)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33117_13813 : (List.range' 13813 5).all (neighborCheck 33117)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33117_13818 : (List.range' 13818 6).all (neighborCheck 33117)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33117_13824 : (List.range' 13824 2).all (neighborCheck 33117)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33117 : (List.range' 33117 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33117 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 10 8
    (checked_append 13808 5 5 partners33117_13808 partners33117_13813)
    (checked_append 13818 6 2 partners33117_13818 partners33117_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33118 : (List.range' 33118 2).all checkCoverage=true := indexed_coverage_range 33118 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33116 : (List.range' 33116 4).all checkCoverage=true :=
  (checked_append 33116 1 3
    cornerBlock33116
    (checked_append 33117 1 2 cornerCoverage33117 cornerBlock33118))
set_option maxRecDepth 20000 in
private theorem partners33120_13808 : (List.range' 13808 5).all (neighborCheck 33120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33120_13813 : (List.range' 13813 5).all (neighborCheck 33120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33120_13818 : (List.range' 13818 6).all (neighborCheck 33120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33120_13824 : (List.range' 13824 2).all (neighborCheck 33120)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33120 : (List.range' 33120 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33120 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 10 8
    (checked_append 13808 5 5 partners33120_13808 partners33120_13813)
    (checked_append 13818 6 2 partners33120_13818 partners33120_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33121 : (List.range' 33121 2).all checkCoverage=true := indexed_coverage_range 33121 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33120 : (List.range' 33120 3).all checkCoverage=true :=
  (checked_append 33120 1 2 cornerCoverage33120 cornerBlock33121)
set_option maxRecDepth 20000 in
private theorem partners33123_13808 : (List.range' 13808 5).all (neighborCheck 33123)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33123_13813 : (List.range' 13813 5).all (neighborCheck 33123)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33123_13818 : (List.range' 13818 5).all (neighborCheck 33123)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33123_13823 : (List.range' 13823 3).all (neighborCheck 33123)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33123 : (List.range' 33123 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33123 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 10 8
    (checked_append 13808 5 5 partners33123_13808 partners33123_13813)
    (checked_append 13818 5 3 partners33123_13818 partners33123_13823)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33124 : (List.range' 33124 2).all checkCoverage=true := indexed_coverage_range 33124 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33123 : (List.range' 33123 3).all checkCoverage=true :=
  (checked_append 33123 1 2 cornerCoverage33123 cornerBlock33124)
set_option maxRecDepth 20000 in
private theorem partners33126_13808 : (List.range' 13808 5).all (neighborCheck 33126)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33126_13813 : (List.range' 13813 5).all (neighborCheck 33126)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33126_13818 : (List.range' 13818 5).all (neighborCheck 33126)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33126_13823 : (List.range' 13823 3).all (neighborCheck 33126)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33126 : (List.range' 33126 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33126 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 10 8
    (checked_append 13808 5 5 partners33126_13808 partners33126_13813)
    (checked_append 13818 5 3 partners33126_13818 partners33126_13823)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33127 : (List.range' 33127 2).all checkCoverage=true := indexed_coverage_range 33127 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33126 : (List.range' 33126 3).all checkCoverage=true :=
  (checked_append 33126 1 2 cornerCoverage33126 cornerBlock33127)
set_option maxRecDepth 20000 in
theorem coverRun33129 : (List.range' 33129 5).all checkCoverage=true := indexed_coverage_range 33129 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33134 : (List.range' 33134 4).all checkCoverage=true := indexed_coverage_range 33134 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33138 : (List.range' 33138 6).all checkCoverage=true := indexed_coverage_range 33138 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33144 : (List.range' 33144 9).all checkCoverage=true := indexed_coverage_range 33144 9 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33153 : (List.range' 33153 1).all checkCoverage=true := indexed_coverage_range 33153 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar61_4 (a : Nat) (lo : 33102≤a) (hi : a<33154) : checkCoverage a=true := by
  by_cases s33123 : a<33123
  ·
    by_cases s33111 : a<33111
    ·
      by_cases s33105 : a<33105
      ·
        exact List.all_eq_true.mp coverRun33102 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33108 : a<33108
        ·
          exact List.all_eq_true.mp coverRun33105 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33108 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33116 : a<33116
      ·
        by_cases s33114 : a<33114
        ·
          exact List.all_eq_true.mp coverRun33111 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33114 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33120 : a<33120
        ·
          exact List.all_eq_true.mp coverRun33116 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33134 : a<33134
    ·
      by_cases s33126 : a<33126
      ·
        exact List.all_eq_true.mp coverRun33123 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33129 : a<33129
        ·
          exact List.all_eq_true.mp coverRun33126 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33129 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33144 : a<33144
      ·
        by_cases s33138 : a<33138
        ·
          exact List.all_eq_true.mp coverRun33134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33138 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33153 : a<33153
        ·
          exact List.all_eq_true.mp coverRun33144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33153 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
