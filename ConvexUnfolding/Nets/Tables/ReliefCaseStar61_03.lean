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
private theorem partners33054_14097 : (List.range' 14097 5).all (neighborCheck 33054)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33054_14102 : (List.range' 14102 6).all (neighborCheck 33054)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33054_14108 : (List.range' 14108 2).all (neighborCheck 33054)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33054 : (List.range' 33054 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33054 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 5 8
    partners33054_14097
    (checked_append 14102 6 2 partners33054_14102 partners33054_14108)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33055 : (List.range' 33055 2).all checkCoverage=true := indexed_coverage_range 33055 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33054 : (List.range' 33054 3).all checkCoverage=true :=
  (checked_append 33054 1 2 cornerCoverage33054 cornerBlock33055)
set_option maxRecDepth 20000 in
private theorem partners33057_14097 : (List.range' 14097 5).all (neighborCheck 33057)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33057_14102 : (List.range' 14102 6).all (neighborCheck 33057)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33057_14108 : (List.range' 14108 2).all (neighborCheck 33057)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33057 : (List.range' 33057 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33057 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 5 8
    partners33057_14097
    (checked_append 14102 6 2 partners33057_14102 partners33057_14108)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33058 : (List.range' 33058 2).all checkCoverage=true := indexed_coverage_range 33058 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33057 : (List.range' 33057 3).all checkCoverage=true :=
  (checked_append 33057 1 2 cornerCoverage33057 cornerBlock33058)
set_option maxRecDepth 20000 in
private theorem partners33060_14097 : (List.range' 14097 5).all (neighborCheck 33060)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33060_14102 : (List.range' 14102 6).all (neighborCheck 33060)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33060_14108 : (List.range' 14108 2).all (neighborCheck 33060)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33060 : (List.range' 33060 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33060 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 5 8
    partners33060_14097
    (checked_append 14102 6 2 partners33060_14102 partners33060_14108)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33061 : (List.range' 33061 2).all checkCoverage=true := indexed_coverage_range 33061 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33060 : (List.range' 33060 3).all checkCoverage=true :=
  (checked_append 33060 1 2 cornerCoverage33060 cornerBlock33061)
set_option maxRecDepth 20000 in
private theorem partners33063_14097 : (List.range' 14097 5).all (neighborCheck 33063)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33063_14102 : (List.range' 14102 6).all (neighborCheck 33063)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33063_14108 : (List.range' 14108 2).all (neighborCheck 33063)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33063 : (List.range' 33063 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33063 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 5 8
    partners33063_14097
    (checked_append 14102 6 2 partners33063_14102 partners33063_14108)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33064 : (List.range' 33064 2).all checkCoverage=true := indexed_coverage_range 33064 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33063 : (List.range' 33063 3).all checkCoverage=true :=
  (checked_append 33063 1 2 cornerCoverage33063 cornerBlock33064)
set_option maxRecDepth 20000 in
private theorem partners33066_14097 : (List.range' 14097 5).all (neighborCheck 33066)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33066_14102 : (List.range' 14102 6).all (neighborCheck 33066)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33066_14108 : (List.range' 14108 2).all (neighborCheck 33066)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33066 : (List.range' 33066 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33066 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 5 8
    partners33066_14097
    (checked_append 14102 6 2 partners33066_14102 partners33066_14108)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33067 : (List.range' 33067 2).all checkCoverage=true := indexed_coverage_range 33067 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33066 : (List.range' 33066 3).all checkCoverage=true :=
  (checked_append 33066 1 2 cornerCoverage33066 cornerBlock33067)
set_option maxRecDepth 20000 in
private theorem partners33069_14097 : (List.range' 14097 5).all (neighborCheck 33069)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33069_14102 : (List.range' 14102 5).all (neighborCheck 33069)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33069_14107 : (List.range' 14107 3).all (neighborCheck 33069)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33069 : (List.range' 33069 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33069 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 5 8
    partners33069_14097
    (checked_append 14102 5 3 partners33069_14102 partners33069_14107)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33070 : (List.range' 33070 2).all checkCoverage=true := indexed_coverage_range 33070 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33069 : (List.range' 33069 3).all checkCoverage=true :=
  (checked_append 33069 1 2 cornerCoverage33069 cornerBlock33070)
set_option maxRecDepth 20000 in
private theorem partners33072_14097 : (List.range' 14097 5).all (neighborCheck 33072)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33072_14102 : (List.range' 14102 5).all (neighborCheck 33072)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33072_14107 : (List.range' 14107 3).all (neighborCheck 33072)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33072 : (List.range' 33072 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33072 14097 13 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 14097 5 8
    partners33072_14097
    (checked_append 14102 5 3 partners33072_14102 partners33072_14107)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33073 : (List.range' 33073 4).all checkCoverage=true := indexed_coverage_range 33073 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33072 : (List.range' 33072 5).all checkCoverage=true :=
  (checked_append 33072 1 4 cornerCoverage33072 cornerBlock33073)
set_option maxRecDepth 20000 in
theorem coverRun33077 : (List.range' 33077 6).all checkCoverage=true := indexed_coverage_range 33077 6 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun33083 : (List.range' 33083 4).all checkCoverage=true := indexed_coverage_range 33083 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33087_13808 : (List.range' 13808 6).all (neighborCheck 33087)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33087_13814 : (List.range' 13814 5).all (neighborCheck 33087)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33087_13819 : (List.range' 13819 5).all (neighborCheck 33087)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33087_13824 : (List.range' 13824 2).all (neighborCheck 33087)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33087 : (List.range' 33087 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33087 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 6 5 partners33087_13808 partners33087_13814)
    (checked_append 13819 5 2 partners33087_13819 partners33087_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33088 : (List.range' 33088 1).all checkCoverage=true := indexed_coverage_range 33088 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33087 : (List.range' 33087 2).all checkCoverage=true :=
  (checked_append 33087 1 1 cornerCoverage33087 cornerBlock33088)
set_option maxRecDepth 20000 in
private theorem cornerBlock33089 : (List.range' 33089 1).all checkCoverage=true := indexed_coverage_range 33089 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33090_13808 : (List.range' 13808 6).all (neighborCheck 33090)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33090_13814 : (List.range' 13814 5).all (neighborCheck 33090)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33090_13819 : (List.range' 13819 5).all (neighborCheck 33090)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33090_13824 : (List.range' 13824 2).all (neighborCheck 33090)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33090 : (List.range' 33090 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33090 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 6 5 partners33090_13808 partners33090_13814)
    (checked_append 13819 5 2 partners33090_13819 partners33090_13824)))

theorem coverRun33089 : (List.range' 33089 2).all checkCoverage=true :=
  (checked_append 33089 1 1 cornerBlock33089 cornerCoverage33090)
set_option maxRecDepth 20000 in
private theorem cornerBlock33091 : (List.range' 33091 2).all checkCoverage=true := indexed_coverage_range 33091 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33093_13808 : (List.range' 13808 5).all (neighborCheck 33093)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33093_13813 : (List.range' 13813 6).all (neighborCheck 33093)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33093_13819 : (List.range' 13819 5).all (neighborCheck 33093)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33093_13824 : (List.range' 13824 2).all (neighborCheck 33093)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33093 : (List.range' 33093 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33093 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 5 6 partners33093_13808 partners33093_13813)
    (checked_append 13819 5 2 partners33093_13819 partners33093_13824)))

theorem coverRun33091 : (List.range' 33091 3).all checkCoverage=true :=
  (checked_append 33091 2 1 cornerBlock33091 cornerCoverage33093)
set_option maxRecDepth 20000 in
private theorem cornerBlock33094 : (List.range' 33094 2).all checkCoverage=true := indexed_coverage_range 33094 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33096_13808 : (List.range' 13808 5).all (neighborCheck 33096)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33096_13813 : (List.range' 13813 6).all (neighborCheck 33096)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33096_13819 : (List.range' 13819 5).all (neighborCheck 33096)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33096_13824 : (List.range' 13824 2).all (neighborCheck 33096)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33096 : (List.range' 33096 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33096 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 5 6 partners33096_13808 partners33096_13813)
    (checked_append 13819 5 2 partners33096_13819 partners33096_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33097 : (List.range' 33097 1).all checkCoverage=true := indexed_coverage_range 33097 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33094 : (List.range' 33094 4).all checkCoverage=true :=
  (checked_append 33094 2 2
    cornerBlock33094
    (checked_append 33096 1 1 cornerCoverage33096 cornerBlock33097))
set_option maxRecDepth 20000 in
private theorem cornerBlock33098 : (List.range' 33098 1).all checkCoverage=true := indexed_coverage_range 33098 1 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners33099_13808 : (List.range' 13808 5).all (neighborCheck 33099)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33099_13813 : (List.range' 13813 6).all (neighborCheck 33099)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33099_13819 : (List.range' 13819 5).all (neighborCheck 33099)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners33099_13824 : (List.range' 13824 2).all (neighborCheck 33099)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage33099 : (List.range' 33099 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 33099 13808 18 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 13808 11 7
    (checked_append 13808 5 6 partners33099_13808 partners33099_13813)
    (checked_append 13819 5 2 partners33099_13819 partners33099_13824)))

set_option maxRecDepth 20000 in
private theorem cornerBlock33100 : (List.range' 33100 2).all checkCoverage=true := indexed_coverage_range 33100 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverRun33098 : (List.range' 33098 4).all checkCoverage=true :=
  (checked_append 33098 1 3
    cornerBlock33098
    (checked_append 33099 1 2 cornerCoverage33099 cornerBlock33100))
theorem coverageStar61_3 (a : Nat) (lo : 33054≤a) (hi : a<33102) : checkCoverage a=true := by
  by_cases s33077 : a<33077
  ·
    by_cases s33063 : a<33063
    ·
      by_cases s33057 : a<33057
      ·
        exact List.all_eq_true.mp coverRun33054 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33060 : a<33060
        ·
          exact List.all_eq_true.mp coverRun33057 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33069 : a<33069
      ·
        by_cases s33066 : a<33066
        ·
          exact List.all_eq_true.mp coverRun33063 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33066 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33072 : a<33072
        ·
          exact List.all_eq_true.mp coverRun33069 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33089 : a<33089
    ·
      by_cases s33083 : a<33083
      ·
        exact List.all_eq_true.mp coverRun33077 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33087 : a<33087
        ·
          exact List.all_eq_true.mp coverRun33083 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33087 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33094 : a<33094
      ·
        by_cases s33091 : a<33091
        ·
          exact List.all_eq_true.mp coverRun33089 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33091 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33098 : a<33098
        ·
          exact List.all_eq_true.mp coverRun33094 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun33098 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
