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
theorem coverRun1965 : (List.range' 1965 16).all checkCoverage=true := indexed_coverage_range 1965 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1981 : (List.range' 1981 16).all checkCoverage=true := indexed_coverage_range 1981 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun1997 : (List.range' 1997 16).all checkCoverage=true := indexed_coverage_range 1997 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2013 : (List.range' 2013 16).all checkCoverage=true := indexed_coverage_range 2013 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2029 : (List.range' 2029 16).all checkCoverage=true := indexed_coverage_range 2029 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2045 : (List.range' 2045 16).all checkCoverage=true := indexed_coverage_range 2045 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2061 : (List.range' 2061 16).all checkCoverage=true := indexed_coverage_range 2061 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2077 : (List.range' 2077 16).all checkCoverage=true := indexed_coverage_range 2077 16 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem coverRun2093 : (List.range' 2093 4).all checkCoverage=true := indexed_coverage_range 2093 4 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2097_6467 : (List.range' 6467 5).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6472 : (List.range' 6472 5).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6477 : (List.range' 6477 5).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6482 : (List.range' 6482 5).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6487 : (List.range' 6487 5).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6492 : (List.range' 6492 5).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6497 : (List.range' 6497 8).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6505 : (List.range' 6505 10).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6515 : (List.range' 6515 10).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6525 : (List.range' 6525 10).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6535 : (List.range' 6535 10).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6545 : (List.range' 6545 10).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6555 : (List.range' 6555 10).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2097_6565 : (List.range' 6565 5).all (neighborCheck 2097)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2097 : (List.range' 2097 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2097 6467 103 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 6467 38 65
    (checked_append 6467 15 23
      (checked_append 6467 5 10
        partners2097_6467
        (checked_append 6472 5 5 partners2097_6472 partners2097_6477))
      (checked_append 6482 10 13
        (checked_append 6482 5 5 partners2097_6482 partners2097_6487)
        (checked_append 6492 5 8 partners2097_6492 partners2097_6497)))
    (checked_append 6505 30 35
      (checked_append 6505 10 20
        partners2097_6505
        (checked_append 6515 10 10 partners2097_6515 partners2097_6525))
      (checked_append 6535 20 15
        (checked_append 6535 10 10 partners2097_6535 partners2097_6545)
        (checked_append 6555 10 5 partners2097_6555 partners2097_6565)))))

theorem coverRun2097 : (List.range' 2097 1).all checkCoverage=true :=
  cornerCoverage2097
set_option maxRecDepth 20000 in
theorem coverRun2098 : (List.range' 2098 2).all checkCoverage=true := indexed_coverage_range 2098 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2100_12714 : (List.range' 12714 5).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12719 : (List.range' 12719 5).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12724 : (List.range' 12724 5).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12729 : (List.range' 12729 5).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12734 : (List.range' 12734 5).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12739 : (List.range' 12739 5).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12744 : (List.range' 12744 6).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12750 : (List.range' 12750 10).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12760 : (List.range' 12760 10).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12770 : (List.range' 12770 10).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12780 : (List.range' 12780 10).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12790 : (List.range' 12790 10).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12800 : (List.range' 12800 10).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12810 : (List.range' 12810 10).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2100_12820 : (List.range' 12820 7).all (neighborCheck 2100)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2100 : (List.range' 2100 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2100 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2100_12714
        (checked_append 12719 5 5 partners2100_12719 partners2100_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2100_12729 partners2100_12734)
        (checked_append 12739 5 6 partners2100_12739 partners2100_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2100_12750 partners2100_12760)
        (checked_append 12770 10 10 partners2100_12770 partners2100_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2100_12790 partners2100_12800)
        (checked_append 12810 10 7 partners2100_12810 partners2100_12820)))))

theorem coverRun2100 : (List.range' 2100 1).all checkCoverage=true :=
  cornerCoverage2100
set_option maxRecDepth 20000 in
theorem coverRun2101 : (List.range' 2101 2).all checkCoverage=true := indexed_coverage_range 2101 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2103_12714 : (List.range' 12714 5).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12719 : (List.range' 12719 5).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12724 : (List.range' 12724 5).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12729 : (List.range' 12729 5).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12734 : (List.range' 12734 5).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12739 : (List.range' 12739 5).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12744 : (List.range' 12744 6).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12750 : (List.range' 12750 10).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12760 : (List.range' 12760 10).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12770 : (List.range' 12770 10).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12780 : (List.range' 12780 10).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12790 : (List.range' 12790 10).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12800 : (List.range' 12800 10).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12810 : (List.range' 12810 10).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2103_12820 : (List.range' 12820 7).all (neighborCheck 2103)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2103 : (List.range' 2103 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2103 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2103_12714
        (checked_append 12719 5 5 partners2103_12719 partners2103_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2103_12729 partners2103_12734)
        (checked_append 12739 5 6 partners2103_12739 partners2103_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2103_12750 partners2103_12760)
        (checked_append 12770 10 10 partners2103_12770 partners2103_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2103_12790 partners2103_12800)
        (checked_append 12810 10 7 partners2103_12810 partners2103_12820)))))

theorem coverRun2103 : (List.range' 2103 1).all checkCoverage=true :=
  cornerCoverage2103
set_option maxRecDepth 20000 in
theorem coverRun2104 : (List.range' 2104 2).all checkCoverage=true := indexed_coverage_range 2104 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
private theorem partners2106_12714 : (List.range' 12714 5).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12719 : (List.range' 12719 5).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12724 : (List.range' 12724 5).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12729 : (List.range' 12729 5).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12734 : (List.range' 12734 5).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12739 : (List.range' 12739 5).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12744 : (List.range' 12744 6).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12750 : (List.range' 12750 10).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12760 : (List.range' 12760 10).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12770 : (List.range' 12770 10).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12780 : (List.range' 12780 10).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12790 : (List.range' 12790 10).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12800 : (List.range' 12800 10).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12810 : (List.range' 12810 10).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
private theorem partners2106_12820 : (List.range' 12820 7).all (neighborCheck 2106)=true := by rw [← Lookup.neighborCheckF_eq]; decide +kernel

private theorem cornerCoverage2106 : (List.range' 2106 1).all checkCoverage=true :=
  cover_single (cover_from_neighbors 2106 12714 113 (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (by rw [← Lookup.startF_packed, ← Lookup.rankOfF_eq]; decide +kernel)
    (checked_append 12714 36 77
    (checked_append 12714 15 21
      (checked_append 12714 5 10
        partners2106_12714
        (checked_append 12719 5 5 partners2106_12719 partners2106_12724))
      (checked_append 12729 10 11
        (checked_append 12729 5 5 partners2106_12729 partners2106_12734)
        (checked_append 12739 5 6 partners2106_12739 partners2106_12744)))
    (checked_append 12750 40 37
      (checked_append 12750 20 20
        (checked_append 12750 10 10 partners2106_12750 partners2106_12760)
        (checked_append 12770 10 10 partners2106_12770 partners2106_12780))
      (checked_append 12790 20 17
        (checked_append 12790 10 10 partners2106_12790 partners2106_12800)
        (checked_append 12810 10 7 partners2106_12810 partners2106_12820)))))

theorem coverRun2106 : (List.range' 2106 1).all checkCoverage=true :=
  cornerCoverage2106
set_option maxRecDepth 20000 in
theorem coverRun2107 : (List.range' 2107 2).all checkCoverage=true := indexed_coverage_range 2107 2 (by rw [← Lookup.coverageF_eq]; decide +kernel)
theorem coverageStar3_8 (a : Nat) (lo : 1965≤a) (hi : a<2109) : checkCoverage a=true := by
  by_cases s2093 : a<2093
  ·
    by_cases s2029 : a<2029
    ·
      by_cases s1997 : a<1997
      ·
        by_cases s1981 : a<1981
        ·
          exact List.all_eq_true.mp coverRun1965 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun1981 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2013 : a<2013
        ·
          exact List.all_eq_true.mp coverRun1997 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2013 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2061 : a<2061
      ·
        by_cases s2045 : a<2045
        ·
          exact List.all_eq_true.mp coverRun2029 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2045 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2077 : a<2077
        ·
          exact List.all_eq_true.mp coverRun2061 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2077 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s2101 : a<2101
    ·
      by_cases s2098 : a<2098
      ·
        by_cases s2097 : a<2097
        ·
          exact List.all_eq_true.mp coverRun2093 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2097 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2100 : a<2100
        ·
          exact List.all_eq_true.mp coverRun2098 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2104 : a<2104
      ·
        by_cases s2103 : a<2103
        ·
          exact List.all_eq_true.mp coverRun2101 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun2103 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2106 : a<2106
        ·
          exact List.all_eq_true.mp coverRun2104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s2107 : a<2107
          ·
            exact List.all_eq_true.mp coverRun2106 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp coverRun2107 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
