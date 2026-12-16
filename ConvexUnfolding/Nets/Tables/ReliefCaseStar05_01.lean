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
theorem coverRun2880 : (List.range' 2880 16).all checkCoverage=true := indexed_coverage_range 2880 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2896 : (List.range' 2896 16).all checkCoverage=true := indexed_coverage_range 2896 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2912 : (List.range' 2912 15).all checkCoverage=true := indexed_coverage_range 2912 15 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2927_12714 : (List.range' 12714 5).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12719 : (List.range' 12719 5).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12724 : (List.range' 12724 5).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12729 : (List.range' 12729 5).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12734 : (List.range' 12734 5).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12739 : (List.range' 12739 5).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12744 : (List.range' 12744 6).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12750 : (List.range' 12750 10).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12760 : (List.range' 12760 10).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12770 : (List.range' 12770 10).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12780 : (List.range' 12780 10).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12790 : (List.range' 12790 10).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12800 : (List.range' 12800 10).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12810 : (List.range' 12810 10).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2927_12820 : (List.range' 12820 7).all (neighborCheck 2927)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2927 : (List.range' 2927 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2927 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2927_12714
        (checked_append 12719 5 5 partners2927_12719 partners2927_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2927_12729 partners2927_12734)
        (checked_append 12739 5 6 partners2927_12739 partners2927_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2927_12750 partners2927_12760)
        (checked_append 12770 10 10 partners2927_12770 partners2927_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2927_12790 partners2927_12800)
        (checked_append 12810 10 7 partners2927_12810 partners2927_12820)))))

theorem coverRun2927 : (List.range' 2927 1).all checkCoverage=true :=
  cornerCoverage2927
set_option maxRecDepth 20000 in
theorem coverRun2928 : (List.range' 2928 16).all checkCoverage=true := indexed_coverage_range 2928 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2944 : (List.range' 2944 3).all checkCoverage=true := indexed_coverage_range 2944 3 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2947_12714 : (List.range' 12714 5).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12719 : (List.range' 12719 5).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12724 : (List.range' 12724 5).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12729 : (List.range' 12729 5).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12734 : (List.range' 12734 5).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12739 : (List.range' 12739 5).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12744 : (List.range' 12744 6).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12750 : (List.range' 12750 10).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12760 : (List.range' 12760 10).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12770 : (List.range' 12770 10).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12780 : (List.range' 12780 10).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12790 : (List.range' 12790 10).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12800 : (List.range' 12800 10).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12810 : (List.range' 12810 10).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2947_12820 : (List.range' 12820 7).all (neighborCheck 2947)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2947 : (List.range' 2947 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2947 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2947_12714
        (checked_append 12719 5 5 partners2947_12719 partners2947_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2947_12729 partners2947_12734)
        (checked_append 12739 5 6 partners2947_12739 partners2947_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2947_12750 partners2947_12760)
        (checked_append 12770 10 10 partners2947_12770 partners2947_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2947_12790 partners2947_12800)
        (checked_append 12810 10 7 partners2947_12810 partners2947_12820)))))

theorem coverRun2947 : (List.range' 2947 1).all checkCoverage=true :=
  cornerCoverage2947
set_option maxRecDepth 20000 in
theorem coverRun2948 : (List.range' 2948 16).all checkCoverage=true := indexed_coverage_range 2948 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2964 : (List.range' 2964 16).all checkCoverage=true := indexed_coverage_range 2964 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2980 : (List.range' 2980 5).all checkCoverage=true := indexed_coverage_range 2980 5 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2985_12714 : (List.range' 12714 5).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12719 : (List.range' 12719 5).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12724 : (List.range' 12724 5).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12729 : (List.range' 12729 5).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12734 : (List.range' 12734 5).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12739 : (List.range' 12739 5).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12744 : (List.range' 12744 6).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12750 : (List.range' 12750 10).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12760 : (List.range' 12760 10).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12770 : (List.range' 12770 10).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12780 : (List.range' 12780 10).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12790 : (List.range' 12790 10).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12800 : (List.range' 12800 10).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12810 : (List.range' 12810 10).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2985_12820 : (List.range' 12820 7).all (neighborCheck 2985)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2985 : (List.range' 2985 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2985 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2985_12714
        (checked_append 12719 5 5 partners2985_12719 partners2985_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2985_12729 partners2985_12734)
        (checked_append 12739 5 6 partners2985_12739 partners2985_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2985_12750 partners2985_12760)
        (checked_append 12770 10 10 partners2985_12770 partners2985_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2985_12790 partners2985_12800)
        (checked_append 12810 10 7 partners2985_12810 partners2985_12820)))))

theorem coverRun2985 : (List.range' 2985 1).all checkCoverage=true :=
  cornerCoverage2985
set_option maxRecDepth 20000 in
theorem coverRun2986 : (List.range' 2986 2).all checkCoverage=true := indexed_coverage_range 2986 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2988_12714 : (List.range' 12714 5).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12719 : (List.range' 12719 5).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12724 : (List.range' 12724 5).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12729 : (List.range' 12729 5).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12734 : (List.range' 12734 5).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12739 : (List.range' 12739 5).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12744 : (List.range' 12744 6).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12750 : (List.range' 12750 10).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12760 : (List.range' 12760 10).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12770 : (List.range' 12770 10).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12780 : (List.range' 12780 10).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12790 : (List.range' 12790 10).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12800 : (List.range' 12800 10).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12810 : (List.range' 12810 10).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2988_12820 : (List.range' 12820 7).all (neighborCheck 2988)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2988 : (List.range' 2988 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2988 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2988_12714
        (checked_append 12719 5 5 partners2988_12719 partners2988_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2988_12729 partners2988_12734)
        (checked_append 12739 5 6 partners2988_12739 partners2988_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2988_12750 partners2988_12760)
        (checked_append 12770 10 10 partners2988_12770 partners2988_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2988_12790 partners2988_12800)
        (checked_append 12810 10 7 partners2988_12810 partners2988_12820)))))

theorem coverRun2988 : (List.range' 2988 1).all checkCoverage=true :=
  cornerCoverage2988
set_option maxRecDepth 20000 in
theorem coverRun2989 : (List.range' 2989 2).all checkCoverage=true := indexed_coverage_range 2989 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar5_1 (a : Nat) (lo : 2880≤a) (hi : a<2991) : checkCoverage a=true := by
  by_cases s2948 : a<2948
  ·
    by_cases s2927 : a<2927
    ·
      by_cases s2896 : a<2896
      ·
        exact List.all_eq_true.mp coverRun2880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2912 : a<2912
        ·
          exact List.all_eq_true.mp coverRun2896 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2912 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2944 : a<2944
      ·
        by_cases s2928 : a<2928
        ·
          exact List.all_eq_true.mp coverRun2927 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2928 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2947 : a<2947
        ·
          exact List.all_eq_true.mp coverRun2944 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2947 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2985 : a<2985
    ·
      by_cases s2964 : a<2964
      ·
        exact List.all_eq_true.mp coverRun2948 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2980 : a<2980
        ·
          exact List.all_eq_true.mp coverRun2964 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2988 : a<2988
      ·
        by_cases s2986 : a<2986
        ·
          exact List.all_eq_true.mp coverRun2985 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2986 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2989 : a<2989
        ·
          exact List.all_eq_true.mp coverRun2988 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2989 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
