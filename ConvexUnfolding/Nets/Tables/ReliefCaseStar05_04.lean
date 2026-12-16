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
private theorem partners3015_12714 : (List.range' 12714 5).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12719 : (List.range' 12719 5).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12724 : (List.range' 12724 5).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12729 : (List.range' 12729 5).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12734 : (List.range' 12734 5).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12739 : (List.range' 12739 5).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12744 : (List.range' 12744 6).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12750 : (List.range' 12750 10).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12760 : (List.range' 12760 10).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12770 : (List.range' 12770 10).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12780 : (List.range' 12780 10).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12790 : (List.range' 12790 10).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12800 : (List.range' 12800 10).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12810 : (List.range' 12810 10).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3015_12820 : (List.range' 12820 7).all (neighborCheck 3015)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage3015 : (List.range' 3015 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 3015 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners3015_12714
        (checked_append 12719 5 5 partners3015_12719 partners3015_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners3015_12729 partners3015_12734)
        (checked_append 12739 5 6 partners3015_12739 partners3015_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners3015_12750 partners3015_12760)
        (checked_append 12770 10 10 partners3015_12770 partners3015_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners3015_12790 partners3015_12800)
        (checked_append 12810 10 7 partners3015_12810 partners3015_12820)))))

theorem coverRun3015 : (List.range' 3015 1).all checkCoverage=true :=
  cornerCoverage3015
set_option maxRecDepth 20000 in
theorem coverRun3016 : (List.range' 3016 2).all checkCoverage=true := indexed_coverage_range 3016 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners3018_12714 : (List.range' 12714 5).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12719 : (List.range' 12719 5).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12724 : (List.range' 12724 5).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12729 : (List.range' 12729 5).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12734 : (List.range' 12734 5).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12739 : (List.range' 12739 5).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12744 : (List.range' 12744 6).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12750 : (List.range' 12750 10).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12760 : (List.range' 12760 10).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12770 : (List.range' 12770 10).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12780 : (List.range' 12780 10).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12790 : (List.range' 12790 10).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12800 : (List.range' 12800 10).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12810 : (List.range' 12810 10).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3018_12820 : (List.range' 12820 7).all (neighborCheck 3018)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage3018 : (List.range' 3018 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 3018 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners3018_12714
        (checked_append 12719 5 5 partners3018_12719 partners3018_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners3018_12729 partners3018_12734)
        (checked_append 12739 5 6 partners3018_12739 partners3018_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners3018_12750 partners3018_12760)
        (checked_append 12770 10 10 partners3018_12770 partners3018_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners3018_12790 partners3018_12800)
        (checked_append 12810 10 7 partners3018_12810 partners3018_12820)))))

theorem coverRun3018 : (List.range' 3018 1).all checkCoverage=true :=
  cornerCoverage3018
set_option maxRecDepth 20000 in
theorem coverRun3019 : (List.range' 3019 2).all checkCoverage=true := indexed_coverage_range 3019 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners3021_12714 : (List.range' 12714 5).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12719 : (List.range' 12719 5).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12724 : (List.range' 12724 5).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12729 : (List.range' 12729 5).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12734 : (List.range' 12734 5).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12739 : (List.range' 12739 5).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12744 : (List.range' 12744 6).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12750 : (List.range' 12750 10).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12760 : (List.range' 12760 10).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12770 : (List.range' 12770 10).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12780 : (List.range' 12780 10).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12790 : (List.range' 12790 10).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12800 : (List.range' 12800 10).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12810 : (List.range' 12810 10).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3021_12820 : (List.range' 12820 7).all (neighborCheck 3021)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage3021 : (List.range' 3021 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 3021 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners3021_12714
        (checked_append 12719 5 5 partners3021_12719 partners3021_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners3021_12729 partners3021_12734)
        (checked_append 12739 5 6 partners3021_12739 partners3021_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners3021_12750 partners3021_12760)
        (checked_append 12770 10 10 partners3021_12770 partners3021_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners3021_12790 partners3021_12800)
        (checked_append 12810 10 7 partners3021_12810 partners3021_12820)))))

theorem coverRun3021 : (List.range' 3021 1).all checkCoverage=true :=
  cornerCoverage3021
set_option maxRecDepth 20000 in
theorem coverRun3022 : (List.range' 3022 2).all checkCoverage=true := indexed_coverage_range 3022 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners3024_12714 : (List.range' 12714 5).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12719 : (List.range' 12719 5).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12724 : (List.range' 12724 5).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12729 : (List.range' 12729 5).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12734 : (List.range' 12734 5).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12739 : (List.range' 12739 5).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12744 : (List.range' 12744 6).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12750 : (List.range' 12750 10).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12760 : (List.range' 12760 10).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12770 : (List.range' 12770 10).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12780 : (List.range' 12780 10).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12790 : (List.range' 12790 10).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12800 : (List.range' 12800 10).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12810 : (List.range' 12810 10).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners3024_12820 : (List.range' 12820 7).all (neighborCheck 3024)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage3024 : (List.range' 3024 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 3024 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners3024_12714
        (checked_append 12719 5 5 partners3024_12719 partners3024_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners3024_12729 partners3024_12734)
        (checked_append 12739 5 6 partners3024_12739 partners3024_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners3024_12750 partners3024_12760)
        (checked_append 12770 10 10 partners3024_12770 partners3024_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners3024_12790 partners3024_12800)
        (checked_append 12810 10 7 partners3024_12810 partners3024_12820)))))

theorem coverRun3024 : (List.range' 3024 1).all checkCoverage=true :=
  cornerCoverage3024
set_option maxRecDepth 20000 in
theorem coverRun3025 : (List.range' 3025 2).all checkCoverage=true := indexed_coverage_range 3025 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar5_4 (a : Nat) (lo : 3015≤a) (hi : a<3027) : checkCoverage a=true := by
  by_cases s3021 : a<3021
  ·
    by_cases s3018 : a<3018
    ·
      by_cases s3016 : a<3016
      ·
        exact List.all_eq_true.mp coverRun3015 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun3016 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3019 : a<3019
      ·
        exact List.all_eq_true.mp coverRun3018 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun3019 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3024 : a<3024
    ·
      by_cases s3022 : a<3022
      ·
        exact List.all_eq_true.mp coverRun3021 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun3022 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3025 : a<3025
      ·
        exact List.all_eq_true.mp coverRun3024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp coverRun3025 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
