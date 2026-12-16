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
private theorem partners3027_12714 : (List.range' 12714 5).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12719 : (List.range' 12719 5).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12724 : (List.range' 12724 5).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12729 : (List.range' 12729 5).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12734 : (List.range' 12734 5).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12739 : (List.range' 12739 5).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12744 : (List.range' 12744 6).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12750 : (List.range' 12750 10).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12760 : (List.range' 12760 10).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12770 : (List.range' 12770 10).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12780 : (List.range' 12780 10).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12790 : (List.range' 12790 10).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12800 : (List.range' 12800 10).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12810 : (List.range' 12810 10).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3027_12820 : (List.range' 12820 7).all (neighborCheck 3027)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage3027 : (List.range' 3027 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 3027 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners3027_12714
        (checked_append 12719 5 5 partners3027_12719 partners3027_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners3027_12729 partners3027_12734)
        (checked_append 12739 5 6 partners3027_12739 partners3027_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners3027_12750 partners3027_12760)
        (checked_append 12770 10 10 partners3027_12770 partners3027_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners3027_12790 partners3027_12800)
        (checked_append 12810 10 7 partners3027_12810 partners3027_12820)))))

theorem coverRun3027 : (List.range' 3027 1).all checkCoverage=true :=
  cornerCoverage3027
set_option maxRecDepth 20000 in
theorem coverRun3028 : (List.range' 3028 16).all checkCoverage=true := indexed_coverage_range 3028 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3044 : (List.range' 3044 16).all checkCoverage=true := indexed_coverage_range 3044 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3060 : (List.range' 3060 16).all checkCoverage=true := indexed_coverage_range 3060 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3076 : (List.range' 3076 16).all checkCoverage=true := indexed_coverage_range 3076 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3092 : (List.range' 3092 16).all checkCoverage=true := indexed_coverage_range 3092 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3108 : (List.range' 3108 16).all checkCoverage=true := indexed_coverage_range 3108 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3124 : (List.range' 3124 16).all checkCoverage=true := indexed_coverage_range 3124 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3140 : (List.range' 3140 16).all checkCoverage=true := indexed_coverage_range 3140 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3156 : (List.range' 3156 16).all checkCoverage=true := indexed_coverage_range 3156 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3172 : (List.range' 3172 16).all checkCoverage=true := indexed_coverage_range 3172 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3188 : (List.range' 3188 16).all checkCoverage=true := indexed_coverage_range 3188 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun3204 : (List.range' 3204 3).all checkCoverage=true := indexed_coverage_range 3204 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar5_5 (a : Nat) (lo : 3027≤a) (hi : a<3207) : checkCoverage a=true := by
  by_cases s3108 : a<3108
  ·
    by_cases s3060 : a<3060
    ·
      by_cases s3028 : a<3028
      ·
        exact List.all_eq_true.mp coverRun3027 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3044 : a<3044
        ·
          exact List.all_eq_true.mp coverRun3028 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun3044 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3076 : a<3076
      ·
        exact List.all_eq_true.mp coverRun3060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3092 : a<3092
        ·
          exact List.all_eq_true.mp coverRun3076 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun3092 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3156 : a<3156
    ·
      by_cases s3124 : a<3124
      ·
        exact List.all_eq_true.mp coverRun3108 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3140 : a<3140
        ·
          exact List.all_eq_true.mp coverRun3124 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun3140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3188 : a<3188
      ·
        by_cases s3172 : a<3172
        ·
          exact List.all_eq_true.mp coverRun3156 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun3172 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3204 : a<3204
        ·
          exact List.all_eq_true.mp coverRun3188 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun3204 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
